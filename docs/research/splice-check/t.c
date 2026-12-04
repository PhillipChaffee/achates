#include <stdio.h>
#include <stddef.h>
#define MPMAX(a, b) ((a) > (b) ? (a) : (b))
#define MPMIN(a, b) ((a) > (b) ? (b) : (a))
struct bstr { unsigned char *start; size_t len; };
static struct bstr bstr_splice(struct bstr str, int start, int end)
{
    if (!str.len) return str;
    if (start < 0) start += str.len;
    if (end < 0) end += str.len;
    end = MPMIN(end, str.len);
    start = MPMAX(start, 0);
    end = MPMAX(end, start);
    str.start += start;
    str.len = end - start;
    return str;
}
int main(void){
  static unsigned char buf[16];
  for (int k=1;k<=2;k++){
    struct bstr s = { buf, (1ull<<31) + k };
    struct bstr r = bstr_splice(s, 0, s.len - k);
    printf("len=2^31+%d end=(int)(len-%d)=%d -> result len %zu\n", k, k, (int)(s.len-k), r.len);
  }
}
