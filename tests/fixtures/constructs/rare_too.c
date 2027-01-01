/* The second unit of rare.c. */
#define UNIT 2
#include "rare.h"

int unit_of_too(int x) { return depends_on_unit(x) + same_everywhere(x); }

long undecided(long);
long use_undecided_too(long x) { return undecided(x); }
