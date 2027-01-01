/* Defined twice, with a different body in each unit that includes it. */
static inline int depends_on_unit(int x) { return x + UNIT; }

/* Defined twice, the same both times. */
static inline int same_everywhere(int x) { return x ^ 1; }
