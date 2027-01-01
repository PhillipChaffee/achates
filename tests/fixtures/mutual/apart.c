/* Called from a part of another file, and in one piece itself. */
static int deeper(int n) { return n ^ 8; }
int apart(int n) { return deeper(n); }
int apart_too(int n) { return apart(n); }
