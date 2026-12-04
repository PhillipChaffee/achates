/* Test data for `achates emit`: floating-point arithmetic in a unit
   compiled with -fno-signed-zeros, which the emitted code assumes away. */
double scale(double x) { return x * 1.5; }

int truncate(double x) { return (int)x; }
