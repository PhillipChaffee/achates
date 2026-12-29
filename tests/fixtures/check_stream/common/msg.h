/* The part of mpv's logging a stream uses; defined in `support.c`. */
#ifndef FIX_MSG_H
#define FIX_MSG_H
struct mp_log;
extern struct mp_log *const mp_null_log;
void mp_msg(struct mp_log *log, int lev, const char *format, ...);
#endif
