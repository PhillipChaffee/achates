/* Test data for `achates emit`: floating-point arithmetic in a unit
   compiled with -ffast-math, which lets the compiler change its results. */
double fast_scale(double x) { return x * 1.5; }
