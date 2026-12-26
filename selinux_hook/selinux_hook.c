/*
 * Audit and filter SELinux access queries that probe Magisk contexts.
 *
 * Transaction queries are filtered at the direct selinuxfs write handlers,
 * where /sys/fs/selinux/access and /sys/fs/selinux/context still have the
 * original query text.  procattr writes are filtered at selinux_setprocattr().
 * Returning -EINVAL for Magisk contexts matches the clean-policy behavior
 * where the Magisk type/context does not exist.
 */

#include <linux/kernel.h>
#include <linux/printk.h>
#include <linux/sched.h>
#include <linux/cred.h>
#include <linux/fs.h>
#include <linux/err.h>
#include <asm/current.h>
#include <asm-generic/rwonce.h>
#include <uapi/asm-generic/errno.h>
#include <uapi/asm-generic/fcntl.h>
#include <uapi/linux/fs.h>
#include <security.h>
#include <ksyms.h>
#include <kallsyms.h>
#include <hook.h>
#include <kpmodule.h>
#include <kputils.h>
#include "selinux_policy.h"

extern unsigned long kallsyms_lookup_name_by_suffix(const char *name);

KPM_NAME("selinux_MAF_fork");
KPM_VERSION("1.1.9.8");
KPM_LICENSE("GPL v3");
KPM_AUTHOR("Admire, 741afb7");
KPM_DESCRIPTION("Audit and reject Magisk /sys/fs/selinux/access probes");

#define CLEAN_POLICYDB_ALLOC_SIZE 0x8000
#define SELINUX_LEGACY_BLOB_QUERY_MAX VERSION(4, 15, 0)
#define contains_case_literal(s, len, lit) contains_case_lit((s), (len), (lit), sizeof(lit) - 1)

#define MAGISK_POLICY_PATH "/.magisk/selinux/load"
#define MAGISK_POLICY_REL_PATH ".magisk/selinux/load"
#define MAGISK_POLICY_MAX_SIZE (8 * 1024 * 1024)
#define CLEAN_EVAL_SCOPE_SLOTS 8
#define SELINUX_STATUS_SIZE 20
#define SELINUX_STATUS_CLEAN_SEQUENCE 4
#define SELINUX_STATUS_CLEAN_POLICYLOAD 1
#define KP_AVD_CLEAN_SEQNO 0
#define SEL_SECCLASS_SECURITY 1
#define SEL_SECINITSID_SECURITY 2
#define SEL_SECURITY__LOAD_POLICY 0x10u
#define SEL_SECURITY__READ_POLICY 0x800u
#define ARRAY_SIZE(arr) (sizeof(arr) / sizeof((arr)[0]))
#define NEWLINE_PROCATTR_WORK_BYTES 44
#define selinux_hook_dbg(fmt, ...) pr_info(fmt, ##__VA_ARGS__)

typedef enum {
    SEL_HOOK_STATE_NORMAL = 0,
    SEL_HOOK_STATE_POLICYDB_REQ,
    SEL_HOOK_STATE_UNSUPORRT
} sel_hook_state_t;

static void *g_funcs[24];
static void *g_hook_befores[24];
static void *g_hook_afters[24];
static int g_hooks;
static int (*security_load_policy_fn)(void *data, size_t len, struct selinux_load_state *load_state);
static int (*security_context_to_sid_fn)(const char *scontext, u32 scontext_len, u32 *out_sid, gfp_t gfp);
static int (*security_context_to_sid_compat_fn)(void *state, const char *scontext, u32 scontext_len,
                                                u32 *out_sid, gfp_t gfp);
struct policydb;
struct policy_file {
    char *data;
    size_t len;
};

static int (*policydb_read_fn)(struct policydb *policydb, struct policy_file *fp);
static void (*policydb_destroy_fn)(struct policydb *policydb);
static unsigned long selinux_inode_setxattr_addr;
static unsigned long context_to_sid_core_addr;
static unsigned long context_to_sid_addr;
static void *(*vmalloc_fn)(unsigned long size);
static void *(*vmalloc_to_page_fn)(const void *addr);
static void (*vfree_fn)(const void *addr);
static struct file *(*filp_open_fn)(const char *filename, int flags, umode_t mode);
static int (*filp_close_fn)(struct file *filp, fl_owner_t id);
static ssize_t (*kernel_read_fn)(struct file *file, void *buf, size_t count, loff_t *pos);
static loff_t (*vfs_llseek_fn)(struct file *file, loff_t offset, int whence);
static int (*policydb_write_fn)(void *policydb, struct policy_file *fp);
static void *(*vmalloc_user_fn)(unsigned long size);
static ssize_t (*simple_read_from_buffer_fn)(char __user *buf, size_t count,
                                             loff_t *ppos, const void *from,
                                             size_t available);
typedef unsigned long (*arch_copy_from_user_fn)(void *dst, const void __user *src, unsigned long n);
static arch_copy_from_user_fn arch_copy_from_user_fn_ptr;
static int (*avc_has_perm_fn)(void *state, u32 ssid, u32 tsid, u16 tclass,
                              u32 requested, void *auditdata);
static void (*security_cred_getsecid_fn)(const struct cred *cred, u32 *secid);
static int (*security_policydb_len_fn)(void *state);
static void *g_selinux_state;

static bool g_selinux_ready;
static bool g_dirty_policy_seen;
static void *g_first_policydb;
static void *g_clean_policy_blob;
static size_t g_clean_policy_len;
static bool g_clean_policy_has_magisk;
static bool g_clean_policydb_direct;
static void *g_clean_policydb;
static u32 g_clean_eval_depth;
static u32 g_selinux_setprocattr_probe_count;
static bool g_policy_capture_in_progress;
static void *g_policy_mirror_blob;
static size_t g_policy_mirror_len;
static bool g_policy_mirror_ready;
static bool g_policy_read_gate_ok;
static bool g_policy_load_gate_ok;
static void *g_policy_mirror_pdb;
static void *g_retired_policydbs[4];
static int g_retired_policydb_count;
static void *g_retired_mirror_blobs[4];
static int g_retired_mirror_count;

struct clean_eval_scope {
    void *task;
    u32 depth;
    u32 inode_depth;
};

static struct clean_eval_scope g_clean_eval_scopes[CLEAN_EVAL_SCOPE_SLOTS];
static unsigned char g_clean_status_bytes[SELINUX_STATUS_SIZE];
static void *g_fake_status_page;
static bool g_status_page_redirect_hooked;

/* Spinlock guards for the scope arrays.  We do not use DEFINE_SPINLOCK +
 * spin_lock() because the running kernel on this device does not export
 * _raw_spin_lock/_raw_spin_unlock through the kfunc ksymtab; the wrapper
 * expands to kf__raw_spin_lock/unknown.  Resolve the raw helpers via
 * kallsyms at init (mirroring vmalloc/vfree/etc.) and call them through
 * a function pointer, matching the convention used elsewhere in this
 * module. */
typedef void (*raw_spin_lock_fn_t)(raw_spinlock_t *lock);
typedef void (*raw_spin_unlock_fn_t)(raw_spinlock_t *lock);
static raw_spin_lock_fn_t g_raw_spin_lock_fn;
static raw_spin_unlock_fn_t g_raw_spin_unlock_fn;
static raw_spinlock_t g_scopes_lock = { .raw_lock = ATOMIC_INIT(0) };

static bool contains_magisk(const char *s, size_t len);
static bool contains_case_lit(const char *s, size_t len, const char *lit, size_t lit_len);
static bool should_bypass_clean_filter(uid_t uid);
static const char *current_comm(void);
static bool use_legacy_clean_blob_query(void);
static bool clean_policydb_redirect_supported(void);
static bool selinux_state_arg_required(void);
static bool selinux_compat_call_needed(void);
static void resolve_required_symbols_once(void);
static void *lookup_name_optional_suffix(const char *base);
static void log_symbol_addr(const char *name, const void *addr);
static void zero_bytes(void *dst, size_t len);
static bool snapshot_magisk_policy_file(const char *reason, bool try_relative);
static bool finish_deferred_policy_capture(hook_fargs4_t *a, const char *stage, bool allow_fallback);
static void before_security_load_policy(hook_fargs4_t *a, void *u);
static void after_security_load_policy(hook_fargs4_t *a, void *u);
static void try_load_clean_policydb_from_blob(const char *reason);
static bool enter_clean_eval_scope(void);
static bool enter_inode_clean_eval_scope(void);
static void leave_clean_eval_scope(void);
static void leave_inode_clean_eval_scope(void);
static bool current_in_clean_eval_scope(void);
static bool current_in_inode_clean_eval_scope(void);
static int install_write_op_hooks(void);
static void record_inline_hook(void *func, void *before, void *after);
static void uninstall_inline_hooks(void);
static void before_selinux_kernel_status_page(hook_fargs4_t *a, void *u);
static bool install_status_page_redirect(void);
static void before_inode_setxattr_old(hook_fargs5_t *a, void *u);
static void before_inode_setxattr_new(hook_fargs6_t *a, void *u);
static void after_inode_setxattr(hook_fargs6_t *a, void *u);
static void before_context_to_sid_core_state(hook_fargs7_t *a, void *u);
static void before_context_to_sid_core_nostate(hook_fargs6_t *a, void *u);
static void before_context_to_sid_state(hook_fargs5_t *a, void *u);
static void before_context_to_sid_nostate(hook_fargs4_t *a, void *u);
static bool install_inode_setxattr_hook(void);
static bool install_context_to_sid_hook(void);
static void before_selinux_netlink_send(hook_fargs2_t *a, void *u);
static void after_selinux_netlink_send(hook_fargs2_t *a, void *u);
static void before_selinux_secctx_to_secid(hook_fargs3_t *a, void *u);
static void after_selinux_secctx_to_secid(hook_fargs3_t *a, void *u);
static bool install_netlink_hooks(void);
static bool install_policy_gates(void);
static bool refresh_policy_mirror(const char *reason);
static void before_sel_read_policy(hook_fargs4_t *a, void *u);
static void before_sel_write_load(hook_fargs4_t *a, void *u);
static bool policy_mirror_serialize(void **out_buf, size_t *out_len);
static void retire_clean_policydb(void *old_policydb);

/*
 * Patch the seqno field (5th whitespace-separated token, formatted as "%u")
 * in a /sys/fs/selinux/access response buffer to new_seqno.
 * Format: "%x %x %x %x %u %x"
 * Returns the new length (may differ if decimal widths differ).
 */
static ssize_t patch_response_seqno(char *buf, ssize_t ret, u32 new_seqno)
{
    char *p = buf;
    char *end = buf + ret;
    char *tok_start;
    char new_str[12];
    int ns_len;
    int tok;
    ssize_t diff;

    if (ret <= 0 || !buf)
        return ret;

    /* Skip 4 space-separated tokens to reach the 5th (seqno) */
    for (tok = 0; tok < 4; tok++) {
        while (p < end && *p == ' ') p++;
        while (p < end && *p != ' ') p++;
    }
    while (p < end && *p == ' ') p++;
    tok_start = p;
    while (p < end && *p != ' ' && *p != '\0' && *p != '\n') p++;

    if (tok_start >= p)
        return ret;

    /* Render new_seqno as decimal */
    {
        u32 v = new_seqno;
        int i = 0;
        char tmp[12];
        if (v == 0) {
            new_str[0] = '0';
            ns_len = 1;
        } else {
            while (v > 0) { tmp[i++] = '0' + (v % 10); v /= 10; }
            for (ns_len = 0; ns_len < i; ns_len++)
                new_str[ns_len] = tmp[i - 1 - ns_len];
        }
    }

    diff = (ssize_t)ns_len - (ssize_t)(p - tok_start);
    if (diff != 0) {
        /* Shift the remainder of the string left or right */
        char *dst = tok_start + ns_len;
        char *src = p;
        size_t move = (size_t)(end - src);
        int j;
        if (diff < 0) {
            for (j = 0; j < (int)move; j++) dst[j] = src[j];
        } else {
            for (j = (int)move - 1; j >= 0; j--) dst[j] = src[j];
        }
        ret += diff;
    }

    {
        int k;
        for (k = 0; k < ns_len; k++)
            tok_start[k] = new_str[k];
    }
    return ret;
}

static void copy_bytes(void *dst, const void *src, size_t len)
{
    size_t i;
    volatile char *d = (volatile char *)dst;
    const volatile char *s = (const volatile char *)src;

    if (!d || !s)
        return;

    for (i = 0; i < len; i++)
        d[i] = s[i];
}

static void zero_bytes(void *dst, size_t len)
{
    size_t i;
    volatile char *d = (volatile char *)dst;

    if (!d)
        return;

    for (i = 0; i < len; i++)
        d[i] = 0;
}

static size_t runtime_page_size(void)
{
    uint64_t tcr_el1;
    uint64_t tg1;

    /* Match KernelPatch's runtime page-size detection for the TTBR1 range. */
    asm volatile("mrs %0, tcr_el1" : "=r"(tcr_el1));
    tg1 = (tcr_el1 >> 30) & 0x3;

    if (tg1 == 1)
        return 16 * 1024;
    if (tg1 == 3)
        return 64 * 1024;
    return 4 * 1024;
}

static void put_u32_le(unsigned char *dst, u32 value)
{
    if (!dst)
        return;

    dst[0] = (unsigned char)(value & 0xff);
    dst[1] = (unsigned char)((value >> 8) & 0xff);
    dst[2] = (unsigned char)((value >> 16) & 0xff);
    dst[3] = (unsigned char)((value >> 24) & 0xff);
}

static u32 get_u32_le(const unsigned char *src)
{
    if (!src)
        return 0;

    return (u32)src[0] |
           ((u32)src[1] << 8) |
           ((u32)src[2] << 16) |
           ((u32)src[3] << 24);
}

static void fill_clean_status_bytes(unsigned char *status)
{
    u32 seq, pload;

    if (!status)
        return;

    /* kernel >= 6.6: detection expects sequence=4 policyload=1
     * kernel <  6.6: detection expects sequence=0 policyload=0
     * (Java isNewKernel() uses >= 6.10 as threshold, we use 6.6 to
     *  be safe and avoid false positives on kernels in between)
     */
    if (kver >= VERSION(6, 7, 0)) {
        seq   = SELINUX_STATUS_CLEAN_SEQUENCE;
        pload = SELINUX_STATUS_CLEAN_POLICYLOAD;
    } else {
        seq   = 0;
        pload = 0;
    }

    zero_bytes(status, SELINUX_STATUS_SIZE);
    put_u32_le(status + 0,  1);
    put_u32_le(status + 4,  seq);
    put_u32_le(status + 8,  1);    /* enforcing — always 1 */
    put_u32_le(status + 12, pload);
    put_u32_le(status + 16, 1);
}

static bool buffer_contains_magisk(const char *buf, size_t len)
{
    return contains_magisk(buf, len);
}

static bool ascii_lower_eq(char a, char b)
{
    if (a >= 'A' && a <= 'Z')
        a = a - 'A' + 'a';
    if (b >= 'A' && b <= 'Z')
        b = b - 'A' + 'a';
    return a == b;
}

static bool str_eq_lit(const char *s, const char *lit)
{
    size_t i;

    if (!s || !lit)
        return false;

    for (i = 0; lit[i]; i++) {
        if (s[i] != lit[i])
            return false;
    }

    return s[i] == '\0';
}

static const char *current_comm(void)
{
    if (task_struct_offset.comm_offset <= 0)
        return "?";

    return get_task_comm(current) ?: "?";
}

static int g_uid_cred_off = -1;
static int g_uid_uid_off = -1;

static inline uid_t fast_current_uid(void)
{
    int co = g_uid_cred_off;
    int uo = g_uid_uid_off;

    if (co >= 0 && uo >= 0) {
        const char *task = (const char *)current;
        const char *credp = *(const char * const *)(task + co);
        if (credp)
            return *(const uid_t *)(credp + uo);
    }
    return current_uid();
}

static inline bool should_bypass_clean_filter(uid_t uid)
{
    return uid < 10000;
}

static bool use_legacy_clean_blob_query(void)
{
    return kver < SELINUX_LEGACY_BLOB_QUERY_MAX;
}

static bool clean_policydb_redirect_supported(void)
{
    /*
     * 4.14 reference basis:
     *   - https://github.com/balgxmr/kernel_xiaomi_cepheus/tree/sixteen
     *   - https://github.com/LineageOS/android_kernel_xiaomi_sm8150/tree/lineage-22.2
     *   - https://android.googlesource.com/kernel/common/+/refs/heads/deprecated/android-4.14-stable
     *
     * Relevant source paths:
     *   - security/selinux/ss/services.c
     *       context_struct_compute_av(struct policydb *policydb, ...)
     *       security_context_to_sid(struct selinux_state *state, ...)
     *       security_load_policy(struct selinux_state *state, ...)
     *   - security/selinux/selinuxfs.c
     *       sel_write_access(), sel_write_context()
     *
     * 这里的 4.14 适配不是单纯按 kver 猜 ABI，而是用上述 cepheus/sm8150
      * 4.14 源码确认 SELinux helper 的真实签名。只要运行时能解析到
      * selinux_state，就认为它符合这组 4.14 stateful SELinux 布局；否则
      * policydb redirect 保持关闭，避免把参数强套到未知布局上。
     *
     * The Xiaomi sm8150/cepheus 4.14 lineage keeps selinux_state and also uses
     * the policydb-argument context_struct_compute_av() signature.  Therefore
     * selinux_state is the runtime confidence signal for using the 4.14
     * stateful SELinux helper signatures and the 6-argument policydb redirect
      * path. Kernels older than this baseline do not install policydb hooks.
     */
    return !use_legacy_clean_blob_query() || g_selinux_state;
}

static bool selinux_compat_call_needed(void)
{
    /*
     * 4.14 参考源码里的 security_context_to_sid() 需要
     * struct selinux_state * 作为第一个参数。这里用 selinux_state
     * 作为运行时信号，避免在没有 stateful ABI 的旧内核上误传参数。
     *
     * security_context_to_sid() is stateful on the 4.14 sources listed above.
     * Keep the state argument through the Android common stateful era, and stop
     * before the newer 6.4+ LSM refactors where this KPM has not been audited.
     */
	return g_selinux_state && selinux_state_arg_required();
}

static bool selinux_state_arg_required(void)
{
    return kver >= VERSION(4, 14, 0) && kver < VERSION(6, 4, 0);
}

struct symbol_cache_entry {
    const char *base;
    size_t len;
    unsigned long addr;
    bool exact;
    bool suffixed;
};

typedef int (*kallsyms_on_each_symbol_nomod_fn)(int (*fn)(void *, const char *, unsigned long),
                                                void *data);

#define SYMBOL_CACHE_ENTRY(name) { name, 0, 0, false, false }

static struct symbol_cache_entry g_symbol_cache[] = {
    SYMBOL_CACHE_ENTRY("_raw_spin_lock"),
    SYMBOL_CACHE_ENTRY("_raw_spin_unlock"),
    SYMBOL_CACHE_ENTRY("copy_from_kernel_nofault"),
    SYMBOL_CACHE_ENTRY("probe_kernel_read"),
    SYMBOL_CACHE_ENTRY("vmalloc"),
    SYMBOL_CACHE_ENTRY("vmalloc_noprof"),
    SYMBOL_CACHE_ENTRY("vmalloc_to_page"),
    SYMBOL_CACHE_ENTRY("vfree"),
    SYMBOL_CACHE_ENTRY("filp_open"),
    SYMBOL_CACHE_ENTRY("filp_close"),
    SYMBOL_CACHE_ENTRY("kernel_read"),
    SYMBOL_CACHE_ENTRY("vfs_llseek"),
    SYMBOL_CACHE_ENTRY("selinux_state"),
    SYMBOL_CACHE_ENTRY("security_load_policy"),
    SYMBOL_CACHE_ENTRY("security_context_to_sid"),
    SYMBOL_CACHE_ENTRY("security_context_to_sid_core"),
    SYMBOL_CACHE_ENTRY("selinux_inode_setxattr"),
    SYMBOL_CACHE_ENTRY("policydb_read"),
    SYMBOL_CACHE_ENTRY("policydb_write"),
    SYMBOL_CACHE_ENTRY("policydb_destroy"),
    SYMBOL_CACHE_ENTRY("vmalloc_user"),
    SYMBOL_CACHE_ENTRY("simple_read_from_buffer"),
    SYMBOL_CACHE_ENTRY("__arch_copy_from_user"),
    SYMBOL_CACHE_ENTRY("sel_read_policy"),
    SYMBOL_CACHE_ENTRY("sel_write_load"),
    SYMBOL_CACHE_ENTRY("avc_has_perm"),
    SYMBOL_CACHE_ENTRY("security_cred_getsecid"),
    SYMBOL_CACHE_ENTRY("security_policydb_len"),
    SYMBOL_CACHE_ENTRY("flex_array_get"),
    SYMBOL_CACHE_ENTRY("avtab_search_node"),
    SYMBOL_CACHE_ENTRY("avtab_search_node_next"),
    SYMBOL_CACHE_ENTRY("cond_compute_av"),
    SYMBOL_CACHE_ENTRY("constraint_expr_eval"),
    SYMBOL_CACHE_ENTRY("type_attribute_bounds_av"),
    SYMBOL_CACHE_ENTRY("selinux_kernel_status_page"),
    SYMBOL_CACHE_ENTRY("selinux_setprocattr"),
    SYMBOL_CACHE_ENTRY("sel_write_access"),
    SYMBOL_CACHE_ENTRY("sel_write_context"),
    SYMBOL_CACHE_ENTRY("context_struct_compute_av"),
    SYMBOL_CACHE_ENTRY("string_to_context_struct"),
    SYMBOL_CACHE_ENTRY("selinux_complete_init"),
    SYMBOL_CACHE_ENTRY("selinux_policy_commit"),
};

#define SYMBOL_CACHE_COUNT (sizeof(g_symbol_cache) / sizeof(g_symbol_cache[0]))

static bool g_symbol_cache_resolved;
static bool g_symbol_cache_walk_complete;

static size_t str_len_safe(const char *s)
{
    const volatile char *p;
    size_t len = 0;

    if (!s)
        return 0;

    /* Keep this as an explicit byte walk so clang/gcc does not fold it into an
     * out-of-line strlen() libcall, which is unavailable in the KPM loader. */
    p = (const volatile char *)s;
    while (p[len])
        len++;
    return len;
}

static bool suffix_contains_cfi(const char *suffix)
{
    size_t i;

    if (!suffix)
        return false;

    for (i = 0; suffix[i]; i++) {
        if (suffix[i] == 'c' && suffix[i + 1] == 'f' && suffix[i + 2] == 'i' &&
            (i == 0 || suffix[i - 1] == '.' || suffix[i - 1] == '$') &&
            (!suffix[i + 3] || suffix[i + 3] == '.' || suffix[i + 3] == '$'))
            return true;
    }
    return false;
}

static bool symbol_name_matches(const char *name, const char *base, size_t len)
{
    size_t i;

    if (!name || !base)
        return false;

    for (i = 0; i < len; i++) {
        if (name[i] != base[i])
            return false;
    }

    return name[len] == '\0';
}

static bool symbol_has_compiler_suffix(const char *name, const char *base, size_t len)
{
    size_t i;

    if (!name || !base || !len)
        return false;

    for (i = 0; i < len; i++) {
        if (name[i] != base[i])
            return false;
    }

    if (!(name[len] == '.' || name[len] == '$') || !name[len + 1])
        return false;

    /* Skip CFI stub variants; they redirect to the real function */
    if (suffix_contains_cfi(name + len + 1))
        return false;

    return true;
}

static void prepare_symbol_cache(void)
{
    size_t i;

    for (i = 0; i < SYMBOL_CACHE_COUNT; i++)
        g_symbol_cache[i].len = str_len_safe(g_symbol_cache[i].base);
}

static void cache_symbol_match(const char *name, unsigned long addr)
{
    size_t i;

    if (!name || !addr)
        return;

    for (i = 0; i < SYMBOL_CACHE_COUNT; i++) {
        struct symbol_cache_entry *entry = &g_symbol_cache[i];

        if (!entry->base || !entry->len || entry->exact)
            continue;

        if (symbol_name_matches(name, entry->base, entry->len)) {
            entry->addr = addr;
            entry->exact = true;
            entry->suffixed = false;
            continue;
        }

        if (!entry->addr &&
            symbol_has_compiler_suffix(name, entry->base, entry->len)) {
            entry->addr = addr;
            entry->suffixed = true;
        }
    }
}

static int cache_symbol_cb(void *data, const char *name,
                           struct module *module, unsigned long addr)
{
    (void)data;
    (void)module;

    cache_symbol_match(name, addr);
    return 0;
}

static int cache_symbol_cb_nomod(void *data, const char *name, unsigned long addr)
{
    (void)data;

    cache_symbol_match(name, addr);
    return 0;
}

static void resolve_required_symbols_once(void)
{
    size_t i;
    u32 found = 0;
    u32 suffixed = 0;
    u32 missing = 0;
    int walk_rc = -ENOENT;
    bool walk_complete = false;

    if (READ_ONCE(g_symbol_cache_resolved))
        return;

    prepare_symbol_cache();

    if (!kallsyms_on_each_symbol) {
        pr_warn("[selinux_hook] kallsyms_on_each_symbol missing; falling back to exact symbol lookups only\n");
        for (i = 0; i < SYMBOL_CACHE_COUNT; i++) {
            unsigned long addr;

            addr = (unsigned long)kallsyms_lookup_name(g_symbol_cache[i].base);
            if (addr) {
                g_symbol_cache[i].addr = addr;
                g_symbol_cache[i].exact = true;
            }
        }
    } else if (kver <= VERSION(6, 1, 0)) {
        walk_rc = kallsyms_on_each_symbol(cache_symbol_cb, NULL);
    } else {
        kallsyms_on_each_symbol_nomod_fn on_each_symbol;

        on_each_symbol = (kallsyms_on_each_symbol_nomod_fn)kallsyms_on_each_symbol;
        walk_rc = on_each_symbol(cache_symbol_cb_nomod, NULL);
    }

	for (i = 0; i < SYMBOL_CACHE_COUNT; i++) {
        if (g_symbol_cache[i].addr) {
            found++;
            if (g_symbol_cache[i].suffixed)
                suffixed++;
        }
    }
    walk_complete = walk_rc == 0 && found > 0;

    if (found == 0 && kallsyms_on_each_symbol) {
        pr_warn("[selinux_hook] kallsyms_on_each_symbol returned no symbols, falling back to kallsyms_lookup_name\n");
        for (i = 0; i < SYMBOL_CACHE_COUNT; i++) {
            unsigned long addr;
            addr = (unsigned long)kallsyms_lookup_name(g_symbol_cache[i].base);
            if (addr) {
                g_symbol_cache[i].addr = addr;
                g_symbol_cache[i].exact = true;
            }
        }
    }

    found = 0;
    suffixed = 0;
    missing = 0;
    for (i = 0; i < SYMBOL_CACHE_COUNT; i++) {
        if (g_symbol_cache[i].addr) {
            found++;
            if (g_symbol_cache[i].suffixed)
                suffixed++;
        } else {
            missing++;
        }
    }

    WRITE_ONCE(g_symbol_cache_walk_complete, walk_complete);
    WRITE_ONCE(g_symbol_cache_resolved, true);
    pr_info("[selinux_hook] symbol cache resolved in one pass: found=%u suffixed=%u missing=%u\n",
            found, suffixed, missing);
}

static struct symbol_cache_entry *find_cached_symbol(const char *base)
{
    size_t i;

    if (!base)
        return NULL;

    for (i = 0; i < SYMBOL_CACHE_COUNT; i++) {
        if (str_eq_lit(base, g_symbol_cache[i].base))
            return &g_symbol_cache[i];
    }

    return NULL;
}

static void *lookup_name_optional_suffix(const char *base)
{
    struct symbol_cache_entry *entry;
    unsigned long addr;

    if (!base)
        return NULL;

    resolve_required_symbols_once();

    entry = find_cached_symbol(base);
    if (entry && entry->addr)
        return (void *)entry->addr;

    addr = (unsigned long)kallsyms_lookup_name(base);
    if (addr && entry) {
        entry->addr = addr;
        entry->exact = true;
        entry->suffixed = false;
    }

    return (void *)addr;
}

struct kp_sym_match_ctx {
    unsigned long addr;
};

static int kp_sym_match_cb(void *data, unsigned long addr)
{
    struct kp_sym_match_ctx *ctx = (struct kp_sym_match_ctx *)data;

    if (!ctx || !addr || (addr >> 48) != 0xffffull)
        return 0;
    ctx->addr = addr;
    return 1;
}

/* Resolve a D-segment data symbol via KernelPatch's exported kallsyms
 * enumerator when the kernel hides data symbols from /proc/kallsyms. */
static bool selinux_state_layout_ok(const void *candidate)
{
    const u8 *p = (const u8 *)candidate;
    unsigned long avc;
    unsigned long ss;

    /* 4.19 struct selinux_state: bool disabled, enforcing, checkreqprot,
     * initialized, policycap[__POLICYDB_CAPABILITY_MAX == 6] -> 10 bytes,
     * padded to 16; then struct selinux_avc *avc and struct selinux_ss *ss.
     * `initialized` is still false during the first security_load_policy()
     * call (it is set at the end of that function), so it is not checked. */
    if (!p || ((unsigned long)p >> 48) != 0xffffull)
        return false;
    avc = *(const unsigned long *)(p + 16);
    ss = *(const unsigned long *)(p + 24);
    return p[0] == 0 && p[1] == 1 && p[2] == 0 &&
           (avc >> 48) == 0xffffull && (ss >> 48) == 0xffffull;
}

static unsigned long lookup_kp_data_symbol(const char *name)
{
    struct kp_sym_match_ctx ctx = { 0 };
    unsigned long addr;

    /* D-segment data symbols are not present in KP's runtime kallsyms
     * (CONFIG_KALLSYMS_ALL=n on this kernel).  Only accept a self-checked
     * selinux_state pointer. */
    kallsyms_on_each_match_symbol(kp_sym_match_cb, name, &ctx);
    if (ctx.addr && selinux_state_layout_ok((void *)ctx.addr))
        return ctx.addr;
    addr = kallsyms_lookup_name_by_suffix(name);
    if (addr && selinux_state_layout_ok((void *)addr))
        return addr;
    return 0;
}

unsigned long selinux_hook_lookup_symbol(const char *name)
{
    unsigned long addr = (unsigned long)lookup_name_optional_suffix(name);

    if (!addr)
        addr = lookup_kp_data_symbol(name);
    return addr;
}

/*
 * Some LTO kernels expose context_struct_compute_av only as a numbered local
 * symbol (for example context_struct_compute_av.72).  Keep this expensive
 * fallback out of the generic lookup path: when kallsyms_on_each_symbol is
 * unusable, probing 256 names for every missing cache entry can stall the
 * synchronous pre-kernel-init KPM loader.
 */
static void *lookup_name_numbered_suffix(const char *base)
{
    struct symbol_cache_entry *entry;
    unsigned long addr;
    char name[64];
    volatile char *name_bytes = (volatile char *)name;
    const volatile char *base_bytes = (const volatile char *)base;
    size_t base_len;
    size_t i;
    size_t pos;
    u32 n;

    if (!base)
        return NULL;

    resolve_required_symbols_once();

    if (READ_ONCE(g_symbol_cache_walk_complete))
        return NULL;

    base_len = str_len_safe(base);
    /* Dot, up to three decimal digits, and the trailing NUL. */
    if (!base_len || base_len + 5 > sizeof(name))
        return NULL;

    /* Volatile byte copies keep clang from lowering this into an unresolved
     * out-of-line memcpy() call in the freestanding KPM image. */
    for (i = 0; i < base_len; i++)
        name_bytes[i] = base_bytes[i];

    for (n = 0; n < 256; n++) {
        pos = base_len;
        name[pos++] = '.';
        if (n >= 100)
            name[pos++] = '0' + (n / 100) % 10;
        if (n >= 10)
            name[pos++] = '0' + (n / 10) % 10;
        name[pos++] = '0' + n % 10;
        name[pos] = '\0';

        addr = (unsigned long)kallsyms_lookup_name(name);
        if (addr) {
            entry = find_cached_symbol(base);
            if (entry) {
                entry->addr = addr;
                entry->exact = false;
                entry->suffixed = true;
            }
            pr_info("[selinux_hook] resolved %s as %s addr=%px\n",
                    base, name, (void *)addr);
            return (void *)addr;
        }
    }

    return NULL;
}

static void log_symbol_addr(const char *name, const void *addr)
{
    pr_info("[selinux_hook] symbol %-36s %s addr=%px\n",
            name ?: "(null)", addr ? "found" : "missing", addr);
}

static ssize_t call_kernel_read_file(struct file *file, void *buf, size_t count, loff_t *pos)
{
    if (!kernel_read_fn)
        return -ENOENT;

    if (kver < VERSION(4, 14, 0)) {
        loff_t offset = pos ? *pos : 0;
        int (*kernel_read_legacy)(struct file *file, loff_t offset, char *addr,
                                  unsigned long count) =
            (void *)kernel_read_fn;
        int rc = kernel_read_legacy(file, offset, (char *)buf,
                                    (unsigned long)count);

        if (pos && rc > 0)
            *pos = offset + rc;
        return rc;
    }

    return kernel_read_fn(file, buf, count, pos);
}

static bool snapshot_policy_file_path(const char *path, const char *source,
                                      const char *reason)
{
    struct file *filp;
    void *data;
    loff_t len;
    loff_t pos;
    ssize_t nread;

    if (!vmalloc_fn)
        return false;
    if (!filp_open_fn || !filp_close_fn || !kernel_read_fn || !vfs_llseek_fn) {
        pr_warn("[selinux_hook] CLEAN Magisk policy file read disabled reason=%s open=%px close=%px read=%px llseek=%px\n",
                reason ?: "(null)", filp_open_fn, filp_close_fn,
                kernel_read_fn, vfs_llseek_fn);
        return false;
    }

    filp = filp_open_fn(path, O_RDONLY, 0);
    if (!filp || IS_ERR(filp)) {
        pr_warn("[selinux_hook] CLEAN Magisk policy open failed reason=%s source=%s path=%s rc=%ld\n",
                reason ?: "(null)", source ?: "unknown", path,
                filp ? PTR_ERR(filp) : -ENOENT);
        return false;
    }

    len = vfs_llseek_fn(filp, 0, SEEK_END);
    if (len <= 0 || len > MAGISK_POLICY_MAX_SIZE) {
        pr_warn("[selinux_hook] CLEAN Magisk policy bad len reason=%s source=%s path=%s len=%lld\n",
                reason ?: "(null)", source ?: "unknown", path, len);
        filp_close_fn(filp, 0);
        return false;
    }
    vfs_llseek_fn(filp, 0, SEEK_SET);

    data = vmalloc_fn((unsigned long)len);
    if (!data) {
        pr_warn("[selinux_hook] CLEAN Magisk policy alloc failed reason=%s source=%s len=%lld\n",
                reason ?: "(null)", source ?: "unknown", len);
        filp_close_fn(filp, 0);
        return false;
    }

    pos = 0;
    nread = call_kernel_read_file(filp, data, (size_t)len, &pos);
    filp_close_fn(filp, 0);
    if (nread != len || pos != len) {
        pr_warn("[selinux_hook] CLEAN Magisk policy read failed reason=%s source=%s read=%ld pos=%lld len=%lld\n",
                reason ?: "(null)", source ?: "unknown", (long)nread, pos, len);
        if (vfree_fn)
            vfree_fn(data);
        return false;
    }

    WRITE_ONCE(g_clean_policy_has_magisk, buffer_contains_magisk(data, (size_t)len));
    WRITE_ONCE(g_clean_policy_len, (size_t)len);
    WRITE_ONCE(g_clean_policy_blob, data);
    pr_info("[selinux_hook] CLEAN Magisk policy snapshot saved reason=%s source=%s path=%s blob=%px len=%zu has_magisk=%d\n",
            reason ?: "(null)", source ?: "unknown", path, data,
            READ_ONCE(g_clean_policy_len), READ_ONCE(g_clean_policy_has_magisk));
    return true;
}

static bool snapshot_magisk_policy_file(const char *reason, bool try_relative)
{
    if (snapshot_policy_file_path(MAGISK_POLICY_PATH, "magisk_file_abs", reason))
        return true;
    if (try_relative &&
        snapshot_policy_file_path(MAGISK_POLICY_REL_PATH, "magisk_file_rel", reason))
        return true;
    return false;
}

static void try_load_clean_policydb_from_blob(const char *reason)
{
    struct policy_file fp;
    struct policydb *policydb;
    void *blob = READ_ONCE(g_clean_policy_blob);
    size_t len = READ_ONCE(g_clean_policy_len);
    int rc;

    if (READ_ONCE(g_clean_policydb))
        return;
    if (!blob || !len)
        return;
    if (!policydb_read_fn || !policydb_destroy_fn || !vmalloc_fn)
        return;

    policydb = (struct policydb *)vmalloc_fn(CLEAN_POLICYDB_ALLOC_SIZE);
    if (!policydb) {
        pr_warn("[selinux_hook] CLEAN policydb_read alloc failed reason=%s size=%u\n",
                reason ?: "(null)", CLEAN_POLICYDB_ALLOC_SIZE);
        return;
    }
    zero_bytes(policydb, CLEAN_POLICYDB_ALLOC_SIZE);

    fp.data = (char *)blob;
    fp.len = len;
    rc = policydb_read_fn(policydb, &fp);
    if (rc) {
        pr_warn("[selinux_hook] CLEAN policydb_read failed reason=%s rc=%d policydb=%px blob=%px len=%zu\n",
                reason ?: "(null)", rc, policydb, blob, len);
        if (policydb_destroy_fn)
            policydb_destroy_fn(policydb);
        if (vfree_fn)
            vfree_fn(policydb);
        return;
    }

    WRITE_ONCE(g_clean_policydb, policydb);
    WRITE_ONCE(g_clean_policydb_direct, true);
    if (!selinux_policy_backend_set(policydb))
        pr_warn("[selinux_hook] CLEAN context backend unavailable; inode relabel hook will stay transparent\n");
    pr_info("[selinux_hook] CLEAN policydb_read saved reason=%s policydb=%px blob=%px len=%zu alloc=%u\n",
            reason ?: "(null)", policydb, blob, len, CLEAN_POLICYDB_ALLOC_SIZE);
}

static void activate_clean_policy_blob(const char *reason)
{
    if (READ_ONCE(g_clean_policy_blob) && READ_ONCE(g_clean_policy_len))
        try_load_clean_policydb_from_blob(reason);
}

static void snapshot_clean_policy(const char *reason)
{
    if (READ_ONCE(g_clean_policy_blob))
        return;
    if (READ_ONCE(g_dirty_policy_seen))
        return;

    if (!snapshot_magisk_policy_file(reason, true))
        return;

    activate_clean_policy_blob(reason);
}

static bool finish_deferred_policy_capture(hook_fargs4_t *a, const char *stage,
                                           bool allow_fallback)
{
    void *data = NULL;
    size_t len = 0;

    if (READ_ONCE(g_clean_policy_blob))
        return true;
    if (READ_ONCE(g_dirty_policy_seen))
        return false;

    if (snapshot_magisk_policy_file(stage, true)) {
        activate_clean_policy_blob(stage);
        return READ_ONCE(g_clean_policy_blob) != NULL;
    }

    if (!allow_fallback) {
        selinux_hook_dbg("[selinux_hook] CLEAN Magisk policy unavailable during %s; waiting for after security_load_policy\n",
                         stage ?: "before");
        return false;
    }

    if (!a)
        return false;

    if (selinux_compat_call_needed()) {
        data = (void *)a->arg1;
        len = (size_t)a->arg2;
    } else {
        data = (void *)a->arg0;
        len = (size_t)a->arg1;
		if (len > MAGISK_POLICY_MAX_SIZE || !len || !data)
		{
			/* Some devices use stateful layouts but do not export the `selinux_state` symbol; 
			 * this execution branch is intended to address this situation. */
			data = (void *)a->arg1;
			len = (size_t)a->arg2;
		}
    }

    if (!data || !len || len > MAGISK_POLICY_MAX_SIZE || !vmalloc_fn) {
        pr_warn("[selinux_hook] CLEAN security_load_policy fallback rejected stage=%s data=%px len=%zu vmalloc=%px\n",
                stage ?: "after", data, len, vmalloc_fn);
        return false;
    }

    {
        void *src = data;
        void *copy = vmalloc_fn((unsigned long)len);

        if (!copy) {
            pr_warn("[selinux_hook] CLEAN security_load_policy fallback alloc failed stage=%s len=%zu\n",
                    stage ?: "after", len);
            return false;
        }
        copy_bytes(copy, src, len);
        data = copy;
    }
    if (!data) {
        pr_warn("[selinux_hook] CLEAN security_load_policy fallback alloc failed stage=%s len=%zu\n",
                stage ?: "after", len);
        return false;
    }

    WRITE_ONCE(g_clean_policy_has_magisk, buffer_contains_magisk(data, len));
    WRITE_ONCE(g_clean_policy_len, len);
    WRITE_ONCE(g_clean_policy_blob, data);
    pr_warn("[selinux_hook] CLEAN policy captured from security_load_policy args stage=%s blob=%px len=%zu has_magisk=%d\n",
            stage ?: "after", data, len, READ_ONCE(g_clean_policy_has_magisk));
    activate_clean_policy_blob(stage ?: "security_load_policy");
    return true;
}

/*
 * selinux_state is a D-segment object that never appears in kallsyms on this
 * kernel (CONFIG_KALLSYMS_ALL=n), but security_load_policy() receives it as
 * its first argument on every 4.19+ load.  Take the pointer from there so the
 * /policy and /load gates can resolve.
 */
static void capture_selinux_state(void *candidate)
{
    if (READ_ONCE(g_selinux_state) || !candidate)
        return;
    if (!selinux_state_layout_ok(candidate))
        return;
    WRITE_ONCE(g_selinux_state, candidate);
    pr_info("[selinux_hook] selinux_state captured from security_load_policy arg0=%px\n",
            candidate);
}

static void before_security_load_policy(hook_fargs4_t *a, void *u)
{
    if (a)
        capture_selinux_state((void *)a->arg0);
    if (READ_ONCE(g_clean_policy_blob) || READ_ONCE(g_policy_capture_in_progress))
        return;

    WRITE_ONCE(g_policy_capture_in_progress, true);
    finish_deferred_policy_capture(a, "before_security_load_policy", false);
    WRITE_ONCE(g_policy_capture_in_progress, false);
}

static void after_security_load_policy(hook_fargs4_t *a, void *u)
{
    if (READ_ONCE(g_clean_policy_blob) || READ_ONCE(g_policy_capture_in_progress))
        return;
    if (a && (long)a->ret)
        return;

    WRITE_ONCE(g_policy_capture_in_progress, true);
    finish_deferred_policy_capture(a, "after_security_load_policy", true);
    WRITE_ONCE(g_policy_capture_in_progress, false);
}

static bool contains_magisk(const char *s, size_t len)
{
    return contains_case_literal(s, len, "magisk");
}

static bool contains_case_lit(const char *s, size_t len, const char *lit, size_t lit_len)
{
    size_t i;
    size_t j;

    if (!s || !lit || !lit_len || len < lit_len)
        return false;

    for (i = 0; i + lit_len <= len; i++) {
        for (j = 0; j < lit_len; j++) {
            if (!ascii_lower_eq(s[i + j], lit[j]))
                break;
        }
        if (j == lit_len)
            return true;
    }

    return false;
}

static bool enter_clean_eval_scope(void)
{
    void *task = current;
    int empty = -1;
    int i;
    u32 depth;
    bool entered = false;

    if (!clean_policydb_redirect_supported())
        return false;
    if (!READ_ONCE(g_clean_policydb))
        return false;

    if (g_raw_spin_lock_fn)
        g_raw_spin_lock_fn(&g_scopes_lock);
    for (i = 0; i < CLEAN_EVAL_SCOPE_SLOTS; i++) {
        if (g_clean_eval_scopes[i].task == task) {
            depth = g_clean_eval_scopes[i].depth + 1;
            g_clean_eval_scopes[i].depth = depth;
            WRITE_ONCE(g_clean_eval_depth, READ_ONCE(g_clean_eval_depth) + 1);
            entered = true;
            break;
        }
        if (empty < 0 && !g_clean_eval_scopes[i].task)
            empty = i;
    }

    if (!entered) {
        if (empty < 0) {
            if (g_raw_spin_unlock_fn)
        g_raw_spin_unlock_fn(&g_scopes_lock);
            pr_warn("[selinux_hook] clean eval scope slots exhausted task=%px comm=%s\n",
                    task, current_comm());
            return false;
        }
        g_clean_eval_scopes[empty].task = task;
        g_clean_eval_scopes[empty].depth = 1;
        g_clean_eval_scopes[empty].inode_depth = 0;
        WRITE_ONCE(g_clean_eval_depth, READ_ONCE(g_clean_eval_depth) + 1);
        entered = true;
    }
    if (g_raw_spin_unlock_fn)
        g_raw_spin_unlock_fn(&g_scopes_lock);
    return true;
}

static bool enter_inode_clean_eval_scope(void)
{
    void *task = current;
    int empty = -1;
    int i;

    if (!clean_policydb_redirect_supported() || !READ_ONCE(g_clean_policydb) ||
        !selinux_policy_backend_ready())
        return false;

    if (g_raw_spin_lock_fn)
        g_raw_spin_lock_fn(&g_scopes_lock);
    for (i = 0; i < CLEAN_EVAL_SCOPE_SLOTS; i++) {
        if (g_clean_eval_scopes[i].task == task) {
            g_clean_eval_scopes[i].depth++;
            g_clean_eval_scopes[i].inode_depth++;
            WRITE_ONCE(g_clean_eval_depth, READ_ONCE(g_clean_eval_depth) + 1);
            if (g_raw_spin_unlock_fn)
                g_raw_spin_unlock_fn(&g_scopes_lock);
            return true;
        }
        if (empty < 0 && !g_clean_eval_scopes[i].task)
            empty = i;
    }
    if (empty < 0) {
        if (g_raw_spin_unlock_fn)
            g_raw_spin_unlock_fn(&g_scopes_lock);
        pr_warn("[selinux_hook] inode clean eval scope slots exhausted task=%px comm=%s\n",
                task, current_comm());
        return false;
    }

    g_clean_eval_scopes[empty].task = task;
    g_clean_eval_scopes[empty].depth = 1;
    g_clean_eval_scopes[empty].inode_depth = 1;
    WRITE_ONCE(g_clean_eval_depth, READ_ONCE(g_clean_eval_depth) + 1);
    if (g_raw_spin_unlock_fn)
        g_raw_spin_unlock_fn(&g_scopes_lock);
    return true;
}

static void leave_clean_eval_scope(void)
{
    void *task = current;
    int i;
    u32 depth;

    if (g_raw_spin_lock_fn)
        g_raw_spin_lock_fn(&g_scopes_lock);
    for (i = 0; i < CLEAN_EVAL_SCOPE_SLOTS; i++) {
        if (g_clean_eval_scopes[i].task != task)
            continue;

        depth = g_clean_eval_scopes[i].depth;
        if (depth > 1) {
            g_clean_eval_scopes[i].depth = depth - 1;
        } else {
            g_clean_eval_scopes[i].depth = 0;
            g_clean_eval_scopes[i].inode_depth = 0;
            g_clean_eval_scopes[i].task = NULL;
        }
        if (READ_ONCE(g_clean_eval_depth))
            WRITE_ONCE(g_clean_eval_depth, READ_ONCE(g_clean_eval_depth) - 1);
        if (g_raw_spin_unlock_fn)
        g_raw_spin_unlock_fn(&g_scopes_lock);
        return;
    }
    if (g_raw_spin_unlock_fn)
        g_raw_spin_unlock_fn(&g_scopes_lock);
}

static void leave_inode_clean_eval_scope(void)
{
    void *task = current;
    int i;

    if (g_raw_spin_lock_fn)
        g_raw_spin_lock_fn(&g_scopes_lock);
    for (i = 0; i < CLEAN_EVAL_SCOPE_SLOTS; i++) {
        if (g_clean_eval_scopes[i].task != task ||
            !g_clean_eval_scopes[i].inode_depth)
            continue;
        g_clean_eval_scopes[i].inode_depth--;
        if (g_clean_eval_scopes[i].depth > 1) {
            g_clean_eval_scopes[i].depth--;
        } else {
            g_clean_eval_scopes[i].depth = 0;
            g_clean_eval_scopes[i].inode_depth = 0;
            g_clean_eval_scopes[i].task = NULL;
        }
        if (READ_ONCE(g_clean_eval_depth))
            WRITE_ONCE(g_clean_eval_depth, READ_ONCE(g_clean_eval_depth) - 1);
        if (g_raw_spin_unlock_fn)
            g_raw_spin_unlock_fn(&g_scopes_lock);
        return;
    }
    if (g_raw_spin_unlock_fn)
        g_raw_spin_unlock_fn(&g_scopes_lock);
}

static bool current_in_clean_eval_scope(void)
{
    void *task;
    int i;
    bool in_scope = false;

    if (!READ_ONCE(g_clean_eval_depth))
        return false;
    task = current;

    if (g_raw_spin_lock_fn)
        g_raw_spin_lock_fn(&g_scopes_lock);
    for (i = 0; i < CLEAN_EVAL_SCOPE_SLOTS; i++) {
        if (g_clean_eval_scopes[i].task == task &&
            g_clean_eval_scopes[i].depth) {
            in_scope = true;
            break;
        }
    }
    if (g_raw_spin_unlock_fn)
        g_raw_spin_unlock_fn(&g_scopes_lock);
    return in_scope;
}

static bool current_in_inode_clean_eval_scope(void)
{
    void *task;
    int i;
    bool in_scope = false;

    if (!READ_ONCE(g_clean_eval_depth))
        return false;
    task = current;

    if (g_raw_spin_lock_fn)
        g_raw_spin_lock_fn(&g_scopes_lock);
    for (i = 0; i < CLEAN_EVAL_SCOPE_SLOTS; i++) {
        if (g_clean_eval_scopes[i].task == task &&
            g_clean_eval_scopes[i].inode_depth) {
            in_scope = true;
            break;
        }
    }
    if (g_raw_spin_unlock_fn)
        g_raw_spin_unlock_fn(&g_scopes_lock);
    return in_scope;
}

/* Hook: selinux_complete_init */
static void after_selinux_complete_init(hook_fargs0_t *a, void *u)
{
    WRITE_ONCE(g_selinux_ready, true);
    selinux_hook_dbg("[selinux_hook] SELinux complete_init done\n");
    snapshot_clean_policy("complete_init");
}

/* Hook: selinux_policy_commit */
static void after_selinux_policy_commit(hook_fargs2_t *a, void *u)
{
    WRITE_ONCE(g_selinux_ready, true);
    selinux_hook_dbg("[selinux_hook] SELinux policy committed, first policydb=%px clean policydb=%px\n",
                     g_first_policydb, READ_ONCE(g_clean_policydb));
    snapshot_clean_policy("policy_commit");
}

static void before_string_to_context_arg0(hook_fargs6_t *a, void *u)
{
    void *clean_policydb;
    (void)u;

    if (!READ_ONCE(g_clean_eval_depth))
        return;
    clean_policydb = READ_ONCE(g_clean_policydb);
    if (clean_policydb && current_in_clean_eval_scope())
        a->arg0 = (uint64_t)clean_policydb;
}

static void before_policydb_arg0(hook_fargs6_t *a, void *u)
{
    void *policydb = (void *)a->arg0;
    void *clean_policydb = READ_ONCE(g_clean_policydb);
    bool bypass = should_bypass_clean_filter(fast_current_uid());
    (void)u;

    if (!clean_policydb_redirect_supported())
        return;

    if (bypass)
        return;

    /*
     * Only calls running in an explicit clean-eval scope may redirect policydb
     * input.  The scope is tied to current so unrelated callers on other tasks
     * remain observational and keep using the live policydb.
     */
    if (current_in_clean_eval_scope() && clean_policydb) {
        a->arg0 = (uint64_t)clean_policydb;
        return;
    }

    if (!policydb)
        return;

    if (!READ_ONCE(g_selinux_ready)) {
        WRITE_ONCE(g_selinux_ready, true);
        selinux_hook_dbg("[selinux_hook] SELinux ready inferred from context_struct_compute_av\n");
    }

    if (!READ_ONCE(g_first_policydb)) {
        WRITE_ONCE(g_first_policydb, policydb);
        selinux_hook_dbg("[selinux_hook] SAVED first policydb @ %px\n", g_first_policydb);
        snapshot_clean_policy("first_compute_av");
        return;
    }

    if (!READ_ONCE(g_dirty_policy_seen) &&
        policydb != READ_ONCE(g_first_policydb) &&
        policydb != READ_ONCE(g_clean_policydb)) {
        WRITE_ONCE(g_dirty_policy_seen, true);
        selinux_hook_dbg("[selinux_hook] policydb changed %px -> %px, Magisk access probes will hit clean-policy EINVAL\n",
                         g_first_policydb, policydb);
    }
}

/* Hook: /sys/fs/selinux/access write handler */
static u64 g_avd_patch_calls;
static u64 g_avd_patch_ok;

static void before_sel_write_access(hook_fargs4_t *a, void *u)
{
    uid_t uid;
    (void)u;

    a->local.data0 = 0; /* patch the response seqno in the after callback */
    a->local.data1 = 1; /* access query (not a context conversion) */
    a->local.data3 = 0;

    uid = fast_current_uid();
    if (should_bypass_clean_filter(uid))
        return;

    /* The seqno the kernel reports is the live policy load counter; expose the
     * initial epoch to app callers regardless of whether the clean policydb
     * redirect is available, so the access response matches the fake status
     * page. */
    a->local.data0 = 1;

    if (enter_clean_eval_scope())
        a->local.data3 = 1;
}

static void before_sel_write_context(hook_fargs4_t *a, void *u)
{
    uid_t uid;
    (void)u;

    a->local.data0 = 0;
    a->local.data1 = 0; /* context conversion: no response seqno to patch */

    uid = fast_current_uid();
    if (should_bypass_clean_filter(uid))
        return;

    if (enter_clean_eval_scope()) {
        a->local.data0 = 1;
        a->local.data3 = 1;
    }
}

static void after_sel_write_common(hook_fargs4_t *a, void *u)
{
    long live_ret;
    ssize_t new_ret;
    (void)u;

    if (a->local.data3)
        leave_clean_eval_scope();

    if (!a->local.data0 || a->local.data1 != 1)
        return;

    g_avd_patch_calls++;
    live_ret = (long)a->ret;
    if (live_ret > 0) {
        char *rbuf = (char *)a->arg1;
        new_ret = patch_response_seqno(rbuf, live_ret, KP_AVD_CLEAN_SEQNO);
        if (new_ret > 0) {
            a->ret = (uint64_t)new_ret;
            g_avd_patch_ok++;
        }
    }
}

static int install_write_op_hooks(void)
{
    unsigned long addr_access, addr_context;
    hook_err_t hook_err;

    if (!clean_policydb_redirect_supported())
        return -EOPNOTSUPP;

    /* Direct symbols are required; no pointer-table fallback is available. */
    addr_access = (unsigned long)lookup_name_optional_suffix("sel_write_access");
    addr_context = (unsigned long)lookup_name_optional_suffix("sel_write_context");
    log_symbol_addr("sel_write_access", (void *)addr_access);
    log_symbol_addr("sel_write_context", (void *)addr_context);

    if (!addr_access) {
        pr_warn("[selinux_hook] sel_write_access unresolved; direct access/context hooks unavailable\n");
        return -EOPNOTSUPP;
    }

    if (g_hooks + (addr_context ? 2 : 1) >
        (int)(sizeof(g_funcs) / sizeof(g_funcs[0])))
        return -ENOSPC;

    pr_info("[selinux_hook] hook sel_write_access argc=3 mode=direct\n");
    hook_err = hook_wrap((void *)addr_access, 3, before_sel_write_access,
                         after_sel_write_common, NULL);
    if (hook_err != HOOK_NO_ERR) {
        pr_err("[selinux_hook] hook sel_write_access failed err=%d\n",
               (int)hook_err);
        return (int)hook_err;
    }
    record_inline_hook((void *)addr_access, before_sel_write_access,
                       after_sel_write_common);
    selinux_hook_dbg("[selinux_hook] inline hook sel_write_access @ %lx\n", addr_access);

    if (addr_context) {
        pr_info("[selinux_hook] hook sel_write_context argc=3 mode=direct\n");
        hook_err = hook_wrap((void *)addr_context, 3,
                             before_sel_write_context,
                             after_sel_write_common, NULL);
        if (hook_err != HOOK_NO_ERR) {
            pr_err("[selinux_hook] hook sel_write_context failed err=%d\n",
                   (int)hook_err);
            hook_unwrap((void *)addr_access, before_sel_write_access,
                        after_sel_write_common);
            g_hooks--;
            g_funcs[g_hooks] = NULL;
            g_hook_befores[g_hooks] = NULL;
            g_hook_afters[g_hooks] = NULL;
            return (int)hook_err;
        }
        record_inline_hook((void *)addr_context, before_sel_write_context,
                           after_sel_write_common);
        selinux_hook_dbg("[selinux_hook] inline hook sel_write_context @ %lx\n", addr_context);
    } else {
        pr_warn("[selinux_hook] sel_write_context not found, context hook skipped\n");
    }
    return 0;
}

static void record_inline_hook(void *func, void *before, void *after)
{
    g_funcs[g_hooks] = func;
    g_hook_befores[g_hooks] = before;
    g_hook_afters[g_hooks] = after;
    g_hooks++;
}

static void uninstall_inline_hooks(void)
{
    int i;

    for (i = 0; i < g_hooks; i++)
        hook_unwrap(g_funcs[i], g_hook_befores[i], g_hook_afters[i]);
    g_hooks = 0;
}

/* Do a fixed, bounded input-dependent pass whose result cannot be optimized
 * away. Short writes are zero-padded; long writes never increase this cost. */
static void account_newline_procattr_payload(const char *value, size_t size)
{
    u32 checksum = 0;
    size_t i;

    for (i = 0; i < NEWLINE_PROCATTR_WORK_BYTES; i++) {
        const u8 byte = i < size ? (u8)value[i] : 0;

        checksum = (checksum << 5) - checksum + byte;
    }
    (void)checksum;
}

/* Hook: selinux_setprocattr(name, value, size) clean-policy wrapper */
static void before_selinux_setprocattr_clean_eval(hook_fargs3_t *a, void *u)
{
    const char *name = (const char *)a->arg0;
    const char *value = (const char *)a->arg1;
    size_t size = (size_t)a->arg2;
    uid_t uid = current_uid();
    u32 n;

    a->local.data0 = 0;

    n = READ_ONCE(g_selinux_setprocattr_probe_count);
    if (n < 16) {
        n++;
        WRITE_ONCE(g_selinux_setprocattr_probe_count, n);
        pr_info("[selinux_hook] PROBE selinux_setprocattr #%u uid=%d comm=%s arg0=%px arg1=%px arg2=%zu\n",
                n, current_uid(), current_comm(), (void *)a->arg0,
                (void *)a->arg1, (size_t)a->arg2);
    }

    if (should_bypass_clean_filter(uid))
        return;
    if (!str_eq_lit(name, "current") && !str_eq_lit(name, "sockcreate"))
        return;

    if (!enter_clean_eval_scope())
        return;
    a->local.data0 = 1;

    /* Apply the same bounded work to newline-prefixed current writes, without
     * scaling with attacker-controlled payload length or changing SELinux results. */
    if (selinux_policy_backend_ready() && value && size && value[0] == '\n')
        account_newline_procattr_payload(value, size);
}

static void after_selinux_setprocattr_clean_eval(hook_fargs3_t *a, void *u)
{
    if (a->local.data0)
        leave_clean_eval_scope();
}

static void before_inode_setxattr_old(hook_fargs5_t *a, void *u)
{
    const char *name = (const char *)a->arg1;

    a->local.data0 = 0;
    if (should_bypass_clean_filter(current_uid()) || !name || !str_eq_lit(name, "security.selinux"))
        return;
    if (enter_inode_clean_eval_scope())
        a->local.data0 = 1;
}

static void before_inode_setxattr_new(hook_fargs6_t *a, void *u)
{
    const char *name = (const char *)a->arg2;

    a->local.data0 = 0;
    if (should_bypass_clean_filter(current_uid()) || !name || !str_eq_lit(name, "security.selinux"))
        return;
    if (enter_inode_clean_eval_scope())
        a->local.data0 = 1;
}

static void after_inode_setxattr(hook_fargs6_t *a, void *u)
{
    if (a->local.data0)
        leave_inode_clean_eval_scope();
}

static void before_context_to_sid_common(hook_fargs7_t *a, const char *context,
                                         u32 context_len, u32 *out_sid,
                                         gfp_t gfp, bool force)
{
    u32 clean_sid = 0;
    int rc;

    if (!(current_in_inode_clean_eval_scope() || current_in_clean_eval_scope()) ||
        force || !selinux_policy_backend_ready())
        return;
    rc = selinux_policy_context_to_sid(context, context_len, &clean_sid, gfp);
    if (rc) {
        a->skip_origin = 1;
        /* The hide contract intentionally collapses all clean-policy lookup
         * failures (including an unknown type/context) to EINVAL.  This is
         * distinct from a backend-unavailable case, which is handled above by
         * leaving the original live-policy call untouched. */
        a->ret = (uint64_t)(long)-EINVAL;
    }
    (void)out_sid;
}

static void before_context_to_sid_core_state(hook_fargs7_t *a, void *u)
{
    before_context_to_sid_common(a, (const char *)a->arg1, (u32)a->arg2,
                                 (u32 *)a->arg3, (gfp_t)a->arg5,
                                 (bool)a->arg6);
}

static void before_context_to_sid_core_nostate(hook_fargs6_t *a, void *u)
{
    before_context_to_sid_common((hook_fargs7_t *)a, (const char *)a->arg0,
                                 (u32)a->arg1, (u32 *)a->arg2,
                                 (gfp_t)a->arg4, (bool)a->arg5);
}

static void before_context_to_sid_state(hook_fargs5_t *a, void *u)
{
    before_context_to_sid_common((hook_fargs7_t *)a, (const char *)a->arg1,
                                 (u32)a->arg2, (u32 *)a->arg3,
                                 (gfp_t)a->arg4, false);
}

static void before_context_to_sid_nostate(hook_fargs4_t *a, void *u)
{
    before_context_to_sid_common((hook_fargs7_t *)a, (const char *)a->arg0,
                                 (u32)a->arg1, (u32 *)a->arg2,
                                 (gfp_t)a->arg3, false);
}

/*
 * Return a clean backing page when an app opens /sys/fs/selinux/status.
 * sel_open_handle_status() stores selinux_kernel_status_page()'s return value
 * in filp->private_data, so redirecting the page factory covers both the read
 * and mmap paths without relying on any private structure offsets.
 */
static void before_selinux_kernel_status_page(hook_fargs4_t *a, void *u)
{
    void *page;

    if (should_bypass_clean_filter(current_uid()))
        return;

    if (!g_fake_status_page || !vmalloc_to_page_fn)
        return;

    page = vmalloc_to_page_fn(g_fake_status_page);
    if (!page)
        return;

    a->ret = (uint64_t)page;
    a->skip_origin = 1;
}

static bool install_status_page_redirect(void)
{
    unsigned long addr;
    hook_err_t err;
    void *page;
    size_t fake_page_size = runtime_page_size();

    if (READ_ONCE(g_status_page_redirect_hooked))
        return true;

    if (!vmalloc_fn || !vmalloc_to_page_fn) {
        pr_warn("[selinux_hook] status page redirect unavailable vmalloc=%px vmalloc_to_page=%px\n",
                vmalloc_fn, vmalloc_to_page_fn);
        return false;
    }

    if (!g_fake_status_page) {
        g_fake_status_page = vmalloc_fn(fake_page_size);
        if (!g_fake_status_page) {
            pr_warn("[selinux_hook] fake status page allocation failed size=%zu\n",
                    fake_page_size);
            return false;
        }
        zero_bytes(g_fake_status_page, fake_page_size);
        copy_bytes(g_fake_status_page, g_clean_status_bytes,
                   sizeof(g_clean_status_bytes));
    }

    page = vmalloc_to_page_fn(g_fake_status_page);
    if (!page) {
        pr_warn("[selinux_hook] cannot translate fake status page to struct page\n");
        return false;
    }

    addr = (unsigned long)lookup_name_optional_suffix("selinux_kernel_status_page");
    if (!addr) {
        pr_warn("[selinux_hook] cannot find selinux_kernel_status_page\n");
        return false;
    }

    /* Both void(void) and stateful page-factory ABIs are safe through the
     * four-register transit: a state argument remains in x0 when present,
     * while a void function ignores it. */
    err = hook_wrap((void *)addr, 1, before_selinux_kernel_status_page,
                    NULL, NULL);
    if (err != HOOK_NO_ERR) {
        pr_warn("[selinux_hook] hook selinux_kernel_status_page failed err=%d\n",
                (int)err);
        return false;
    }

    record_inline_hook((void *)addr, before_selinux_kernel_status_page, NULL);
    WRITE_ONCE(g_status_page_redirect_hooked, true);
    pr_info("[selinux_hook] status page redirect installed factory=%px fake_page=%px backing=%px size=%zu\n",
            (void *)addr, g_fake_status_page, page, fake_page_size);
    return true;
}

static bool install_inode_setxattr_hook(void)
{
    unsigned long addr;
    hook_err_t err;
    bool modern;
    void *before;
    int argc;

    addr = (unsigned long)lookup_name_optional_suffix("selinux_inode_setxattr");
    selinux_inode_setxattr_addr = addr;
    modern = kver >= VERSION(5, 12, 0);
    before = modern ? (void *)before_inode_setxattr_new
                    : (void *)before_inode_setxattr_old;
    argc = modern ? 6 : 5;

    pr_info("[selinux_hook] inode_setxattr ABI=%s argc=%d addr=%px\n",
            modern ? "new" : "old", argc, (void *)addr);
    if (!addr) {
        pr_warn("[selinux_hook] inode_setxattr unavailable: selinux_inode_setxattr unresolved\n");
        return false;
    }
    if (g_hooks >= (int)(sizeof(g_funcs) / sizeof(g_funcs[0]))) {
        pr_warn("[selinux_hook] inode_setxattr unavailable: hook record slots exhausted\n");
        return false;
    }

    err = modern
        ? hook_wrap((void *)addr, 6, before_inode_setxattr_new,
                    after_inode_setxattr, NULL)
        : hook_wrap((void *)addr, 5, before_inode_setxattr_old,
                    after_inode_setxattr, NULL);
    if (err != HOOK_NO_ERR) {
        pr_warn("[selinux_hook] inode_setxattr unavailable: hook install failed err=%d\n",
                (int)err);
        return false;
    }
    record_inline_hook((void *)addr, before, after_inode_setxattr);
    pr_info("[selinux_hook] inode_setxattr installed ABI=%s addr=%px\n",
            modern ? "new" : "old", (void *)addr);
    return true;
}

/*
 * Socket / netlink relabel path.
 *
 * A NETLINK_SELINUX socket label is changed with
 * setxattr("/proc/self/fd/<fd>", "security.selinux", ctx), which lands in
 * selinux_inode_setxattr() and is covered by the inode hook above.  Two more
 * entry points reach the same context parser without touching an inode:
 *   - selinux_secctx_to_secid()  (SCM_SECURITY / netlabel socket labels)
 *   - selinux_netlink_send()     (per-message netlink permission checks)
 * Both run in the caller's task context, so a clean-eval scope opened around
 * them keeps the socket path on the clean policy as well.
 */
static void before_selinux_netlink_send(hook_fargs2_t *a, void *u)
{
    a->local.data0 = 0;
    if (should_bypass_clean_filter(fast_current_uid()))
        return;
    if (enter_clean_eval_scope())
        a->local.data0 = 1;
}

static void after_selinux_netlink_send(hook_fargs2_t *a, void *u)
{
    if (a->local.data0)
        leave_clean_eval_scope();
}

static void before_selinux_secctx_to_secid(hook_fargs3_t *a, void *u)
{
    a->local.data0 = 0;
    if (should_bypass_clean_filter(fast_current_uid()))
        return;
    if (enter_clean_eval_scope())
        a->local.data0 = 1;
}

static void after_selinux_secctx_to_secid(hook_fargs3_t *a, void *u)
{
    if (a->local.data0)
        leave_clean_eval_scope();
}

static bool install_netlink_hooks(void)
{
    unsigned long addr;
    hook_err_t err;
    bool any = false;

    if (!clean_policydb_redirect_supported())
        return false;

    addr = (unsigned long)lookup_name_optional_suffix("selinux_netlink_send");
    if (addr && g_hooks < (int)(sizeof(g_funcs) / sizeof(g_funcs[0]))) {
        err = hook_wrap((void *)addr, 2, before_selinux_netlink_send,
                        after_selinux_netlink_send, NULL);
        if (err == HOOK_NO_ERR) {
            record_inline_hook((void *)addr, before_selinux_netlink_send,
                               after_selinux_netlink_send);
            pr_info("[selinux_hook] netlink_send clean-eval hook installed @ %lx\n", addr);
            any = true;
        } else {
            pr_warn("[selinux_hook] hook selinux_netlink_send failed err=%d\n", (int)err);
        }
    } else if (!addr) {
        pr_warn("[selinux_hook] selinux_netlink_send unresolved, netlink path skipped\n");
    }

    addr = (unsigned long)lookup_name_optional_suffix("selinux_secctx_to_secid");
    if (addr && g_hooks < (int)(sizeof(g_funcs) / sizeof(g_funcs[0]))) {
        err = hook_wrap((void *)addr, 3, before_selinux_secctx_to_secid,
                        after_selinux_secctx_to_secid, NULL);
        if (err == HOOK_NO_ERR) {
            record_inline_hook((void *)addr, before_selinux_secctx_to_secid,
                               after_selinux_secctx_to_secid);
            pr_info("[selinux_hook] secctx_to_secid clean-eval hook installed @ %lx\n", addr);
            any = true;
        } else {
            pr_warn("[selinux_hook] hook selinux_secctx_to_secid failed err=%d\n", (int)err);
        }
    } else if (!addr) {
        pr_warn("[selinux_hook] selinux_secctx_to_secid unresolved, socket secctx path skipped\n");
    }

    return any;
}

static bool install_context_to_sid_hook(void)
{
    unsigned long addr;
    hook_err_t err;
    bool stateful;
    bool core;
    int argc;
    void *before;
    const char *symbol;

    /* Kernels older than 5.5 parse contexts inside string_to_context_struct(),
     * which the policydb-arg0 redirect already covers.  Installing the
     * context-to-SID hook there as well lets socket/netlink relabels resolve
     * against the clean backend directly instead of relying on the arg0 swap. */
    if (kver < VERSION(5, 5, 0))
        pr_info("[selinux_hook] context-to-SID hook: legacy kernel, %s ABI\n",
                selinux_state_arg_required() ? "state" : "nostate");
    if (g_hooks >= (int)(sizeof(g_funcs) / sizeof(g_funcs[0]))) {
        pr_warn("[selinux_hook] context-to-SID hook unavailable: hook record slots exhausted\n");
        return false;
    }

    stateful = selinux_state_arg_required();
    addr = (unsigned long)lookup_name_optional_suffix("security_context_to_sid_core");
    core = addr != 0;
    if (core) {
        context_to_sid_core_addr = addr;
        argc = stateful ? 7 : 6;
        before = stateful ? (void *)before_context_to_sid_core_state
                          : (void *)before_context_to_sid_core_nostate;
        symbol = "security_context_to_sid_core";
        err = stateful
            ? hook_wrap((void *)addr, 7, before_context_to_sid_core_state, NULL, NULL)
            : hook_wrap((void *)addr, 6, before_context_to_sid_core_nostate, NULL, NULL);
    } else {
        addr = (unsigned long)lookup_name_optional_suffix("security_context_to_sid");
        context_to_sid_addr = addr;
        if (!addr) {
            pr_warn("[selinux_hook] context-to-SID hook unavailable: core and wrapper symbols missing\n");
            return false;
        }
        argc = stateful ? 5 : 4;
        before = stateful ? (void *)before_context_to_sid_state
                          : (void *)before_context_to_sid_nostate;
        symbol = "security_context_to_sid";
        err = stateful
            ? hook_wrap((void *)addr, 5, before_context_to_sid_state, NULL, NULL)
            : hook_wrap((void *)addr, 4, before_context_to_sid_nostate, NULL, NULL);
    }

    pr_info("[selinux_hook] context-to-SID candidate symbol=%s ABI=%s argc=%d addr=%px\n",
            symbol, stateful ? "state" : "nostate", argc, (void *)addr);
    if (err != HOOK_NO_ERR) {
        pr_warn("[selinux_hook] context-to-SID hook unavailable: %s install failed err=%d\n",
                symbol, (int)err);
        return false;
    }
    record_inline_hook((void *)addr, before, NULL);
    pr_info("[selinux_hook] context-to-SID hook installed symbol=%s ABI=%s addr=%px\n",
            symbol, stateful ? "state" : "nostate", (void *)addr);
    return true;
}

/*
 * Borrowed /policy mirror and /load absorption (from SELinux_hide_Ind / se_qi),
 * adapted for 4.19 KPM without D-segment data-symbol or BTF dependencies.
 * Retired policydbs/mirrors stay in bounded slot arrays until unload: on 4.19
 * avc_ss_reset() -> synchronize_net() can deadlock an RCU read-side hook, so
 * no inline free / AVC flush is performed here.
 */
static const struct cred *fast_current_cred(void)
{
    int co = g_uid_cred_off;

    if (co >= 0)
        return *(const struct cred * const *)((const char *)current + co);
    return NULL;
}

static bool policy_avc_allowed(u32 requested)
{
    void *state = READ_ONCE(g_selinux_state);
    const struct cred *cred;
    u32 ssid = 0;

    if (!state || !avc_has_perm_fn || !security_cred_getsecid_fn)
        return false;
    cred = fast_current_cred();
    if (!cred)
        return false;
    security_cred_getsecid_fn(cred, &ssid);
    if (!ssid)
        return false;
    return avc_has_perm_fn(state, ssid, SEL_SECINITSID_SECURITY,
                           SEL_SECCLASS_SECURITY, requested, NULL) == 0;
}

static bool policy_mirror_serialize(void **out_buf, size_t *out_len)
{
    struct policy_file fp;
    void *buf;
    int rc;
    int need;

    *out_buf = NULL;
    *out_len = 0;
    if (!policydb_write_fn || !vmalloc_user_fn || !vfree_fn)
        return false;
    if (!READ_ONCE(g_clean_policydb))
        return false;

    /* Linux 4.19 policydb_write()/put_entry() do not bound-check fp.len.
     * Use the live policy size as an upper bound before calling
     * policydb_write() on the clean policydb. */
    need = (g_selinux_state && security_policydb_len_fn)
        ? security_policydb_len_fn(g_selinux_state) : 0;
    if (need <= 0 || (size_t)need > MAGISK_POLICY_MAX_SIZE)
        return false;

    buf = vmalloc_user_fn((unsigned long)need);
    if (!buf)
        return false;

    fp.data = (char *)buf;
    fp.len = (size_t)need;
    rc = policydb_write_fn(READ_ONCE(g_clean_policydb), &fp);
    if (rc || fp.len > (size_t)need) {
        pr_warn("[selinux_hook] mirror serialize failed rc=%d need=%d left=%zu\\n",
                rc, need, fp.len);
        vfree_fn(buf);
        return false;
    }

    *out_buf = buf;
    *out_len = (size_t)need - (size_t)fp.len;
    return true;
}

static bool refresh_policy_mirror(const char *reason)
{
    void *buf = NULL;
    size_t len = 0;
    void *old_buf;
    int i;

    if (READ_ONCE(g_policy_capture_in_progress))
        return false;
    if (g_policy_mirror_ready && g_policy_mirror_pdb == READ_ONCE(g_clean_policydb))
        return true;

    WRITE_ONCE(g_policy_capture_in_progress, true);
    if (policy_mirror_serialize(&buf, &len)) {
        old_buf = READ_ONCE(g_policy_mirror_blob);
        WRITE_ONCE(g_policy_mirror_blob, buf);
        WRITE_ONCE(g_policy_mirror_len, len);
        WRITE_ONCE(g_policy_mirror_ready, true);
        WRITE_ONCE(g_policy_mirror_pdb, READ_ONCE(g_clean_policydb));
        /* Retain former mirror buffers until unload; a concurrent
         * simple_read_from_buffer() may still hold a pointer to one. */
        if (old_buf && g_retired_mirror_count < ARRAY_SIZE(g_retired_mirror_blobs)) {
            for (i = 0; i < ARRAY_SIZE(g_retired_mirror_blobs); i++)
                if (g_retired_mirror_blobs[i] == old_buf)
                    break;
            if (i == ARRAY_SIZE(g_retired_mirror_blobs))
                g_retired_mirror_blobs[g_retired_mirror_count++] = old_buf;
        }
        pr_info("[selinux_hook] policy mirror refreshed reason=%s len=%zu\\n",
                reason ?: "(null)", len);
    }
    WRITE_ONCE(g_policy_capture_in_progress, false);
    return READ_ONCE(g_policy_mirror_ready);
}

static void retire_clean_policydb(void *old_policydb)
{
    int i;

    if (!old_policydb)
        return;
    for (i = 0; i < ARRAY_SIZE(g_retired_policydbs); i++) {
        if (g_retired_policydbs[i] == old_policydb)
            return;
    }
    if (g_retired_policydb_count >= ARRAY_SIZE(g_retired_policydbs))
        return;
    g_retired_policydbs[g_retired_policydb_count++] = old_policydb;
}

static void absorb_policy_blob(const char *buf, size_t count, const char *reason)
{
    struct policy_file fp;
    struct policydb *new_pdb;
    void *old_pdb;
    void *old_blob;
    int rc;

    if (!buf || !count || count > MAGISK_POLICY_MAX_SIZE ||
        !policydb_read_fn || !policydb_destroy_fn || !vmalloc_fn)
        return;

    new_pdb = (struct policydb *)vmalloc_fn(CLEAN_POLICYDB_ALLOC_SIZE);
    if (!new_pdb) {
        pr_warn("[selinux_hook] /load absorb alloc failed reason=%s\\n",
                reason ?: "(null)");
        return;
    }
    zero_bytes(new_pdb, CLEAN_POLICYDB_ALLOC_SIZE);

    fp.data = (char *)buf;
    fp.len = count;
    rc = policydb_read_fn(new_pdb, &fp);
    if (rc) {
        pr_warn("[selinux_hook] /load absorb policydb_read failed rc=%d len=%zu\\n",
                rc, count);
        policydb_destroy_fn(new_pdb);
        vfree_fn(new_pdb);
        return;
    }

    old_pdb = READ_ONCE(g_clean_policydb);
    old_blob = READ_ONCE(g_clean_policy_blob);
    WRITE_ONCE(g_clean_policydb, new_pdb);
    WRITE_ONCE(g_clean_policydb_direct, true);
    WRITE_ONCE(g_clean_policy_blob, (void *)buf);
    WRITE_ONCE(g_clean_policy_len, count);
    WRITE_ONCE(g_clean_policy_has_magisk, buffer_contains_magisk(buf, count));
    retire_clean_policydb(old_pdb);
    if (old_blob && old_blob != buf && vfree_fn)
        vfree_fn(old_blob);
    selinux_policy_backend_update(new_pdb);
    refresh_policy_mirror("sel_write_load");
    pr_info("[selinux_hook] /load absorbed reason=%s len=%zu mirror=%zu\\n",
            reason ?: "(null)", count, READ_ONCE(g_policy_mirror_len));
}

/* sel_read_policy(filp, buf, count, ppos): serve clean mirror to privileged readers */
static void before_sel_read_policy(hook_fargs4_t *a, void *u)
{
    char __user *buf = (char __user *)a->arg1;
    size_t count = (size_t)a->arg2;
    loff_t *ppos = (loff_t *)a->arg3;

    (void)u;
    if (should_bypass_clean_filter(fast_current_uid()))
        return;
    if (!READ_ONCE(g_policy_read_gate_ok) ||
        !simple_read_from_buffer_fn || !READ_ONCE(g_policy_mirror_ready)) {
        a->ret = (uint64_t)(long)-EACCES;
        a->skip_origin = 1;
        return;
    }
    if (!policy_avc_allowed(SEL_SECURITY__READ_POLICY)) {
        a->ret = (uint64_t)(long)-EACCES;
        a->skip_origin = 1;
        return;
    }
    if (!refresh_policy_mirror("sel_read_policy") ||
        !READ_ONCE(g_policy_mirror_blob)) {
        a->ret = (uint64_t)(long)-EACCES;
        a->skip_origin = 1;
        return;
    }

    a->ret = (uint64_t)simple_read_from_buffer_fn(
        buf, count, ppos, READ_ONCE(g_policy_mirror_blob),
        READ_ONCE(g_policy_mirror_len));
    a->skip_origin = 1;
}

/* sel_write_load(file, buf, count, ppos): absorb privileged policy blobs */
static void before_sel_write_load(hook_fargs4_t *a, void *u)
{
    const char __user *ubuf = (const char __user *)a->arg1;
    size_t count = (size_t)a->arg2;
    void *data;

    (void)u;
    if (should_bypass_clean_filter(fast_current_uid()))
        return;
    if (!READ_ONCE(g_policy_load_gate_ok)) {
        a->ret = (uint64_t)(long)-EACCES;
        a->skip_origin = 1;
        return;
    }
    if (!policy_avc_allowed(SEL_SECURITY__LOAD_POLICY)) {
        a->ret = (uint64_t)(long)-EACCES;
        a->skip_origin = 1;
        return;
    }
    if (!arch_copy_from_user_fn_ptr || !vmalloc_fn || !vfree_fn ||
        !count || count > MAGISK_POLICY_MAX_SIZE || (long)a->arg3 != 0) {
        a->ret = (uint64_t)(long)(count > MAGISK_POLICY_MAX_SIZE ? -EFBIG : -EINVAL);
        a->skip_origin = 1;
        return;
    }

    data = vmalloc_fn((unsigned long)count);
    if (!data) {
        a->ret = (uint64_t)(long)-ENOMEM;
        a->skip_origin = 1;
        return;
    }
    if (arch_copy_from_user_fn_ptr(data, ubuf, (unsigned long)count) == 0) {
        absorb_policy_blob((const char *)data, count, "sel_write_load");
        vfree_fn(data);
        a->ret = (uint64_t)count;
        a->skip_origin = 1;
        return;
    }
    vfree_fn(data);
    a->ret = (uint64_t)(long)-EFAULT;
    a->skip_origin = 1;
}

static bool install_policy_gates(void)
{
    unsigned long addr_read, addr_load;
    hook_err_t err;

    if (!clean_policydb_redirect_supported() ||
        !policydb_read_fn || !policydb_write_fn ||
        !vmalloc_fn || !vmalloc_user_fn || !vfree_fn ||
        !simple_read_from_buffer_fn || !arch_copy_from_user_fn_ptr ||
        !security_policydb_len_fn || !avc_has_perm_fn ||
        !security_cred_getsecid_fn)
        return false;

    addr_read = (unsigned long)lookup_name_optional_suffix("sel_read_policy");
    addr_load = (unsigned long)lookup_name_optional_suffix("sel_write_load");
    log_symbol_addr("sel_read_policy", (void *)addr_read);
    log_symbol_addr("sel_write_load", (void *)addr_load);

    if (addr_read && g_hooks < (int)(sizeof(g_funcs) / sizeof(g_funcs[0]))) {
        err = hook_wrap((void *)addr_read, 4, before_sel_read_policy, NULL, NULL);
        if (err == HOOK_NO_ERR) {
            record_inline_hook((void *)addr_read, before_sel_read_policy, NULL);
            WRITE_ONCE(g_policy_read_gate_ok, true);
            pr_info("[selinux_hook] /policy read gate installed @ %lx\\n", addr_read);
        } else {
            pr_warn("[selinux_hook] /policy read gate hook failed err=%d\\n", (int)err);
        }
    }
    if (addr_load && g_hooks < (int)(sizeof(g_funcs) / sizeof(g_funcs[0]))) {
        err = hook_wrap((void *)addr_load, 4, before_sel_write_load, NULL, NULL);
        if (err == HOOK_NO_ERR) {
            record_inline_hook((void *)addr_load, before_sel_write_load, NULL);
            WRITE_ONCE(g_policy_load_gate_ok, true);
            pr_info("[selinux_hook] /load gate installed @ %lx\\n", addr_load);
        } else {
            pr_warn("[selinux_hook] /load gate hook failed err=%d\\n", (int)err);
        }
    }
    return READ_ONCE(g_policy_mirror_ready) &&
           READ_ONCE(g_policy_read_gate_ok) &&
           READ_ONCE(g_policy_load_gate_ok);
}

static long init(const char *args, const char *event, void *__user r)
{
    unsigned long addr;
    int rc;

    selinux_hook_dbg("[selinux_hook] init event=%s\n", event ?: "(null)");

    /* Initialize clean status bytes based on kernel version */
    fill_clean_status_bytes(g_clean_status_bytes);
    selinux_hook_dbg("[selinux_hook] clean status: kver=%u.%u seq=%u pload=%u\n",
                     (unsigned)(kver >> 16), (unsigned)((kver >> 8) & 0xff),
                     get_u32_le(g_clean_status_bytes + 4),
                     get_u32_le(g_clean_status_bytes + 12));
    pr_info("[selinux_hook] kernel kver=%x legacy_blob_abi=%d\n",
            kver, use_legacy_clean_blob_query() ? 1 : 0);
    resolve_required_symbols_once();

    /* Cache task->cred and cred->uid offsets for inline UID reads on hot path */
    g_uid_cred_off = task_struct_offset.cred_offset;
    g_uid_uid_off = cred_offset.uid_offset;
    pr_info("[selinux_hook] fast uid offsets: cred_off=%d uid_off=%d\n",
            g_uid_cred_off, g_uid_uid_off);

    /* Raw spinlock helpers — kfunc wrappers are not exported on this kernel,
     * so resolve through kallsyms and call via function pointer.  The locks
     * become no-ops if resolution fails, which is acceptable for these
     * scope arrays (they only see per-task scope entry/exit pairs that
     * are also serialized against themselves). */
    g_raw_spin_lock_fn = (raw_spin_lock_fn_t)lookup_name_optional_suffix("_raw_spin_lock");
    g_raw_spin_unlock_fn = (raw_spin_unlock_fn_t)lookup_name_optional_suffix("_raw_spin_unlock");
    if (!g_raw_spin_lock_fn || !g_raw_spin_unlock_fn)
        pr_warn("[selinux_hook] raw_spin_lock/unlock unresolved: lock=%px unlock=%px; scope/cache lock will be a no-op\n",
                g_raw_spin_lock_fn, g_raw_spin_unlock_fn);

    vmalloc_fn = (void *)lookup_name_optional_suffix("vmalloc");
    if (!vmalloc_fn)
        vmalloc_fn = (void *)lookup_name_optional_suffix("vmalloc_noprof");
    vmalloc_to_page_fn = (void *)lookup_name_optional_suffix("vmalloc_to_page");
    vfree_fn = (void *)lookup_name_optional_suffix("vfree");
    filp_open_fn = (void *)lookup_name_optional_suffix("filp_open");
    filp_close_fn = (void *)lookup_name_optional_suffix("filp_close");
    kernel_read_fn = (void *)lookup_name_optional_suffix("kernel_read");
    vfs_llseek_fn = (void *)lookup_name_optional_suffix("vfs_llseek");
    g_selinux_state = (void *)lookup_kp_data_symbol("selinux_state");
    if (!filp_open_fn || !filp_close_fn || !kernel_read_fn || !vfs_llseek_fn)
        pr_warn("[selinux_hook] cannot find file-read symbols: filp_open=%px filp_close=%px kernel_read=%px vfs_llseek=%px\n",
                filp_open_fn, filp_close_fn, kernel_read_fn, vfs_llseek_fn);
    security_load_policy_fn = (void *)lookup_name_optional_suffix("security_load_policy");
    security_context_to_sid_fn = (void *)lookup_name_optional_suffix("security_context_to_sid");
    security_context_to_sid_compat_fn = (void *)security_context_to_sid_fn;
    policydb_read_fn = (void *)lookup_name_optional_suffix("policydb_read");
    policydb_write_fn = (void *)lookup_name_optional_suffix("policydb_write");
    policydb_destroy_fn = (void *)lookup_name_optional_suffix("policydb_destroy");
    vmalloc_user_fn = (void *)lookup_name_optional_suffix("vmalloc_user");
    simple_read_from_buffer_fn = (void *)lookup_name_optional_suffix("simple_read_from_buffer");
    arch_copy_from_user_fn_ptr =
        (arch_copy_from_user_fn)lookup_name_optional_suffix("__arch_copy_from_user");
    avc_has_perm_fn = (void *)lookup_name_optional_suffix("avc_has_perm");
    security_cred_getsecid_fn = (void *)lookup_name_optional_suffix("security_cred_getsecid");
    security_policydb_len_fn = (void *)lookup_name_optional_suffix("security_policydb_len");
    log_symbol_addr("avc_has_perm", (void *)avc_has_perm_fn);
    log_symbol_addr("security_cred_getsecid", (void *)security_cred_getsecid_fn);
    log_symbol_addr("security_policydb_len", (void *)security_policydb_len_fn);
    log_symbol_addr("policydb_write", (void *)policydb_write_fn);
    log_symbol_addr("vmalloc_user", (void *)vmalloc_user_fn);
    log_symbol_addr("simple_read_from_buffer", (void *)simple_read_from_buffer_fn);
    log_symbol_addr("__arch_copy_from_user", (void *)arch_copy_from_user_fn_ptr);
    log_symbol_addr("kallsyms_on_each_match_symbol", (void *)kallsyms_on_each_match_symbol);
    log_symbol_addr("kallsyms_lookup_name_by_suffix", (void *)kallsyms_lookup_name_by_suffix);
    log_symbol_addr("selinux_state", g_selinux_state);
    log_symbol_addr("security_context_to_sid", (void *)security_context_to_sid_fn);
    log_symbol_addr("security_load_policy", (void *)security_load_policy_fn);
    log_symbol_addr("policydb_read", (void *)policydb_read_fn);
    log_symbol_addr("policydb_destroy", (void *)policydb_destroy_fn);
    pr_info("[selinux_hook] compat route: state_calls=%d policydb_redirect=%d\n",
            selinux_compat_call_needed() ? 1 : 0,
            clean_policydb_redirect_supported() ? 1 : 0);
    if (selinux_compat_call_needed())
        pr_info("[selinux_hook] SELinux compat calls enabled kver=%x state=%px\n",
                kver, g_selinux_state);
    /* Keep the clean policy snapshot available to redirect-capable hooks. */
    snapshot_clean_policy("module_init");
    /* Only use the stock precompiled policy blob when no clean Magisk
     * policy snapshot exists.  Never call security_read_policy(NULL, ...)
     * on this kernel: it dereferences state->ss and panics immediately. */
    /* Do not snapshot /odm/etc/selinux/precompiled_sepolicy as the clean
     * policy: it is an older build that lacks the types and contexts the live
     * policy gained later, and evaluating context_to_sid / setcontext against
     * it denies every app process transition (zygote aborts).  Only a blob
     * captured from security_load_policy() or the Magisk policy file may be
     * parsed into g_clean_policydb. */
    if (!security_context_to_sid_fn)
        pr_warn("[selinux_hook] cannot find security_context_to_sid, procattr clean-policy redirect unavailable\n");
    if (!policydb_read_fn || !policydb_destroy_fn)
        pr_warn("[selinux_hook] cannot find policydb_read/policydb_destroy, clean policydb redirect disabled\n");
    pr_info("[selinux_hook] CLEAN context backend ready=%d\n",
            selinux_policy_backend_ready() ? 1 : 0);

    /* These hooks are deliberately best-effort.  A missing symbol or an ABI
     * mismatch must leave the stock SELinux path available and must not abort
     * the rest of the module. */
    install_inode_setxattr_hook();
    install_context_to_sid_hook();
    install_netlink_hooks();
    install_policy_gates();

    bool status_page_redirect = false;
    status_page_redirect = install_status_page_redirect();
    if (status_page_redirect) pr_info("[selinux_hook] status page redirect successfully\n");
    else pr_warn("[selinux_hook] status page redirect failed\n");
    /* On failure, leave the kernel's native status mmap path untouched. */

    if (!security_load_policy_fn) {
        pr_warn("[selinux_hook] cannot find security_load_policy, deferred clean policy capture disabled\n");
    } else if (!READ_ONCE(g_clean_policydb)) {
        int argc = selinux_compat_call_needed() ? 4 : 3;

        record_inline_hook((void *)security_load_policy_fn,
                           before_security_load_policy,
                           after_security_load_policy);
        pr_info("[selinux_hook] hook security_load_policy argc=%d for deferred Magisk policy capture\n", argc);
        hook_wrap((void *)security_load_policy_fn, argc,
                  before_security_load_policy, after_security_load_policy, NULL);
    } else {
        selinux_hook_dbg("[selinux_hook] security_load_policy capture skipped; clean policy already loaded\n");
    }

    if (clean_policydb_redirect_supported()) {
        addr = (unsigned long)lookup_name_optional_suffix("selinux_setprocattr");
        if (addr) {
            record_inline_hook((void *)addr, before_selinux_setprocattr_clean_eval,
                               after_selinux_setprocattr_clean_eval);
            selinux_hook_dbg("[selinux_hook] hook selinux_setprocattr argc=3 clean-eval\n");
            hook_wrap((void *)addr, 3, before_selinux_setprocattr_clean_eval,
                      after_selinux_setprocattr_clean_eval, NULL);
        } else {
            pr_warn("[selinux_hook] cannot find selinux_setprocattr\n");
        }
    } else {
        selinux_hook_dbg("[selinux_hook] skip selinux_setprocattr clean-eval; policydb redirect unsupported\n");
    }

    if (clean_policydb_redirect_supported()) {
        rc = install_write_op_hooks();
        if (rc == -EOPNOTSUPP) {
            pr_warn("[selinux_hook] direct selinuxfs write hooks unavailable; continuing without access/context redirect\n");
        } else if (rc) {
            uninstall_inline_hooks();
            return rc;
        }
    } else {
        selinux_hook_dbg("[selinux_hook] skip /access and /context hooks; policydb redirect unsupported\n");
    }

    /* Policydb redirect hooks / policydb 重定向 hooks. */
	addr = (unsigned long)lookup_name_optional_suffix("context_struct_compute_av");
	if (!addr)
		addr = (unsigned long)lookup_name_numbered_suffix("context_struct_compute_av");
    if (addr && clean_policydb_redirect_supported()) {
        record_inline_hook((void *)addr, before_policydb_arg0, NULL);
        pr_info("[selinux_hook] hook context_struct_compute_av argc=6\n");
        hook_wrap((void *)addr, 6, before_policydb_arg0, NULL, NULL);
    } else if (!addr) {
        pr_warn("[selinux_hook] cannot find context_struct_compute_av\n");
    } else {
        selinux_hook_dbg("[selinux_hook] skip context_struct_compute_av; policydb redirect unsupported\n");
    }

    addr = (unsigned long)lookup_name_optional_suffix("string_to_context_struct");
    if (addr) {
        if (clean_policydb_redirect_supported()) {
            record_inline_hook((void *)addr, before_string_to_context_arg0, NULL);
            pr_info("[selinux_hook] hook string_to_context_struct argc=5 (lean)\n");
            hook_wrap((void *)addr, 5, before_string_to_context_arg0, NULL, NULL);
        }
    } else {
        pr_warn("[selinux_hook] cannot find string_to_context_struct\n");
    }

    addr = (unsigned long)lookup_name_optional_suffix("selinux_complete_init");
    if (addr) {
        record_inline_hook((void *)addr, NULL, after_selinux_complete_init);
        pr_info("[selinux_hook] hook selinux_complete_init argc=0\n");
        hook_wrap((void *)addr, 0, NULL, after_selinux_complete_init, NULL);
    } else {
        pr_warn("[selinux_hook] cannot find selinux_complete_init\n");
    }

    addr = (unsigned long)lookup_name_optional_suffix("selinux_policy_commit");
    if (addr) {
        int argc = selinux_compat_call_needed() ? 2 : 1;

        record_inline_hook((void *)addr, NULL, after_selinux_policy_commit);
        pr_info("[selinux_hook] hook selinux_policy_commit argc=%d mode=%s\n",
                argc, selinux_compat_call_needed() ? "state+load_state" : "load_state");
        hook_wrap((void *)addr, argc, NULL, after_selinux_policy_commit, NULL);
    } else {
        pr_warn("[selinux_hook] cannot find selinux_policy_commit\n");
    }

    selinux_hook_dbg("[selinux_hook] %d hooks installed\n", g_hooks);
    return 0;
}

static long exit_(void *__user r)
{
    uninstall_inline_hooks();

    /* The backend owns an independent sidtab but borrows the parsed policydb;
     * tear it down before releasing that policydb. */
    /* Hot-swap safety: intentionally keep clean sidtab/policy allocations alive until reboot. */

    /*
     * The fake page is returned through selinux_kernel_status_page() and may
     * still be referenced by already-open status files or VMAs.  Freeing it
     * here prevents a persistent vmalloc leak, but deliberately accepts the
     * resulting stale-reference/UAF risk during module unload.
     */
    WRITE_ONCE(g_status_page_redirect_hooked, false);

    WRITE_ONCE(g_policy_capture_in_progress, false);

    (void)vfree_fn;

    selinux_hook_dbg("[selinux_hook] exited\n");
    return 0;
}

static sel_hook_state_t module_get_working_mode(void) // Used to identify the working mode
{
    bool redirect_supported = clean_policydb_redirect_supported();
    bool has_clean_policydb = READ_ONCE(g_clean_policydb) != NULL;

    if (!redirect_supported)
        return SEL_HOOK_STATE_UNSUPORRT;
    if (!has_clean_policydb)
        return SEL_HOOK_STATE_POLICYDB_REQ;
    return SEL_HOOK_STATE_NORMAL;
}

static long control(const char* args, char* __user out_msg, int outlen)
{
    sel_hook_state_t state;
    const char *state_str;
    int copied;
    size_t len;

    if (!args || !out_msg || outlen <= 0)
        return -EINVAL;

    if (str_eq_lit(args, "mode")) {
        state = module_get_working_mode();
        switch (state) {
        case SEL_HOOK_STATE_NORMAL:
            state_str = "NORMAL";
            break;
        case SEL_HOOK_STATE_POLICYDB_REQ:
            state_str = "POLICYDB_REQ";
            break;
        case SEL_HOOK_STATE_UNSUPORRT:
            state_str = "UNSUPORRT";
            break;
        default:
            state_str = "UNKNOWN";
            break;
        }

        len = str_len_safe(state_str);
        if (outlen < len)
            return -EINVAL;
        
        copied = compat_copy_to_user(out_msg, state_str, (int)len);
        if (copied != (int)len)
            return -EFAULT;
        
        return 0;
    }
    
    if (str_eq_lit(args, "gates")) {
        static const char *const names[4] = { "state=", "mirror=", "read=", "load=" };
        bool flags[4];
        char buf[64];
        int pos = 0;
        int i;

        flags[0] = READ_ONCE(g_selinux_state) != NULL;
        flags[1] = READ_ONCE(g_policy_mirror_ready);
        flags[2] = READ_ONCE(g_policy_read_gate_ok);
        flags[3] = READ_ONCE(g_policy_load_gate_ok);
        for (i = 0; i < 4; i++) {
            size_t nl = str_len_safe(names[i]);

            copy_bytes(buf + pos, names[i], nl);
            pos += (int)nl;
            buf[pos++] = flags[i] ? '1' : '0';
            buf[pos++] = (i == 3) ? '\n' : ' ';
        }

        len = (size_t)pos;
        if (outlen < (int)len)
            return -EINVAL;
        copied = compat_copy_to_user(out_msg, buf, (int)len);
        if (copied != (int)len)
            return -EFAULT;
        return 0;
    }

    if (str_eq_lit(args, "avd")) {
        char buf[64];
        int pos = 0;
        u64 v[2];
        int i;

        v[0] = READ_ONCE(g_avd_patch_calls);
        v[1] = READ_ONCE(g_avd_patch_ok);
        for (i = 0; i < 2; i++) {
            char tmp[24];
            int t = 0;
            u64 x = v[i];

            if (x == 0)
                tmp[t++] = '0';
            while (x > 0) {
                tmp[t++] = (char)('0' + (x % 10));
                x /= 10;
            }
            while (t > 0)
                buf[pos++] = tmp[--t];
            buf[pos++] = (i == 0) ? '/' : '\n';
        }
        len = (size_t)pos;
        if (outlen < (int)len)
            return -EINVAL;
        copied = compat_copy_to_user(out_msg, buf, (int)len);
        if (copied != (int)len)
            return -EFAULT;
        return 0;
    }

    return -EINVAL;
}

KPM_INIT(init);
KPM_CTL0(control);
KPM_EXIT(exit_);
