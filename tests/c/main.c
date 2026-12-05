#include <stdio.h>
#include "lib.h"

double c_apply(double (*f)(double), double x) { return f(x) + 1.0; }

int main(void) {
    printf("%d\n", glorious_add(40, 2));
    Point m = glorious_midpoint((Point){1.0, 2.0}, (Point){3.0, 8.0});
    printf("%.1f %.1f\n", m.x, m.y);
    Box3 b = glorious_widen((Box3){10, 20, 7, {0, 0, 0}, 1.5, 41});
    printf("%d %d %d %.1f %lld\n", b.lo, b.hi, b.tag, b.scale, (long long)b.extra);
    int xs[4] = {1, 2, 3, 4};
    printf("%lld\n", (long long)glorious_sum(xs, 4));
    printf("%.2f\n", glorious_apply(3.0));
    return 0;
}
