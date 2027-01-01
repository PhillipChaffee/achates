/* Two files whose functions call each other, which Lean's imports cannot:
   the emitter cuts each file into parts, a part after all it calls. */
int ping_first(int n);
int pong_second(int n);
int pong_odd(int n);
int apart(int n);

int ping_first(int n) { return n ^ 1; }

int ping_same_part(int n) { return ping_first(n) ^ 2; }

int ping_third(int n) { return pong_second(n) ^ ping_same_part(n); }

static int within_a(int n);
static int within_b(int n) { return n ? within_a(n - 1) : pong_second(n); }
static int within_a(int n) { return n ? within_b(n - 1) : 1; }
int ping_recursive(int n) { return within_a(n); }

int ping_even(int n) { return n ? pong_odd(n - 1) : 1; }

int ping_to_apart(int n) { return apart(n); }
