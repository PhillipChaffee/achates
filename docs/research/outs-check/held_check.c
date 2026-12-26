/* The callers of `mp_append_escaped_string`, run on random strings, each
   call checked against two hypotheses of that function's theorem. Built and
   run by held_check.py, which says what is checked and copies the callers'
   text out of mpv's sources: `json.inc` is misc/json.c, and `expand.inc` is
   `expand_escaped_string` of player/command.c. */
#include "ta/ta.c"
#include "misc/bstr.c"
#include "common/common.c"

#include <setjmp.h>
#include <stdio.h>
#include <string.h>

static jmp_buf out;
static int n_calls, n_not_held, n_is_parent;

/* `Equiv.EscapeFirst`: a backslash with no quote before it. */
static bool escape_first(bstr s)
{
    for (size_t i = 0; i < s.len; i++) {
        if (s.start[i] == '"')
            return false;
        if (s.start[i] == '\\')
            return true;
    }
    return false;
}

/* The function, for the callers below: a call outside a hypothesis is
   counted, and its caller left there. */
static bool checked(void *ctx, bstr *dst, bstr *src)
{
    n_calls++;
    bool held = dst->start || escape_first(*src);
    bool is_parent = ctx && ctx == (void *)dst->start;
    n_not_held += !held;
    n_is_parent += is_parent;
    if (!held || is_parent)
        longjmp(out, 1);
    return mp_append_escaped_string(ctx, dst, src);
}
#define mp_append_escaped_string checked

#include "json.inc"

/* What `expand_escaped_string` names besides: the expansion of properties,
   which comes after the calls. */
struct command_ctx { int properties; };
struct MPContext { struct command_ctx *command_ctx; };
static char *m_properties_expand_string(int *p, const char *s, void *c, int a)
{
    return talloc_strdup(NULL, s ? s : "");
}
#include "expand.inc"

static unsigned long long state = 88172645463325252ull;
static unsigned rnd(unsigned n)
{
    state ^= state << 13;
    state ^= state >> 7;
    state ^= state << 17;
    return state % n;
}

/* A string of up to 11 bytes from the few that the two callers tell apart. */
static void random_bytes(char *s)
{
    static const char some[] = "ab\"\\\\nx0u4";
    int len = rnd(12);
    for (int i = 0; i < len; i++)
        s[i] = some[rnd(sizeof(some) - 1)];
    s[len] = '\0';
}

static void report(const char *caller)
{
    printf("%s: %d calls, %d with no allocation and no escape ahead, %d with the buffer as "
           "the parent\n", caller, n_calls, n_not_held, n_is_parent);
    n_calls = n_not_held = n_is_parent = 0;
}

int main(void)
{
    struct command_ctx cmd = {0};
    struct MPContext mpctx = {&cmd};
    char text[64];
    for (int i = 0; i < 200000; i++) {
        text[0] = '"';
        random_bytes(text + 1);
        strcat(text, "\"");
        char *src = text;
        void *tmp = talloc_new(NULL);
        struct mpv_node node;
        if (!setjmp(out))
            read_str(tmp, &node, &src);
        talloc_free(tmp);
    }
    int json = n_not_held + n_is_parent;
    report("misc/json.c read_str");
    for (int i = 0; i < 200000; i++) {
        random_bytes(text);
        if (!setjmp(out))
            talloc_free(expand_escaped_string(&mpctx, text, 0));
    }
    int parent = n_is_parent;
    report("player/command.c expand_escaped_string");
    return json || parent;
}
