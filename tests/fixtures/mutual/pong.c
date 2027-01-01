int ping_first(int n);
int ping_third(int n);
int ping_recursive(int n);
int ping_even(int n);

int pong_second(int n) { return ping_first(n) ^ 4; }

int pong_fourth(int n) { return ping_third(n) ^ pong_second(n); }

int pong_fifth(int n) { return pong_fourth(n) ^ ping_recursive(n); }

int pong_odd(int n) { return n ? ping_even(n - 1) : 0; }
