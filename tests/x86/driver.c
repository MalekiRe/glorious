#include <stdio.h>
#include <stdint.h>
#include <math.h>

extern int64_t add_mul(int64_t a, int64_t b, int64_t c);
extern int64_t sum_to(int64_t n);
extern int64_t fib(int64_t n);
extern int64_t gcd(int64_t a, int64_t b);
extern int64_t dot_struct(int64_t x1, int64_t y1, int64_t x2, int64_t y2);
extern double f64_fma_like(double a, double b, double c);

int main(void) {
    int fails = 0;
    if (add_mul(6, 7, 1) != 43) { printf("FAIL add_mul=%ld\n", (long)add_mul(6,7,1)); fails++; }
    if (sum_to(100) != 5050) { printf("FAIL sum_to=%ld\n", (long)sum_to(100)); fails++; }
    if (fib(10) != 55) { printf("FAIL fib=%ld\n", (long)fib(10)); fails++; }
    if (fib(20) != 6765) { printf("FAIL fib20=%ld\n", (long)fib(20)); fails++; }
    if (gcd(1071, 462) != 21) { printf("FAIL gcd=%ld\n", (long)gcd(1071,462)); fails++; }
    if (dot_struct(3, 4, 5, 6) != 39) { printf("FAIL dot=%ld\n", (long)dot_struct(3,4,5,6)); fails++; }
    double fv = f64_fma_like(2.5, 4.0, 1.25);
    if (fabs(fv - 11.25) > 1e-12) { printf("FAIL f64=%f\n", fv); fails++; }
    if (fails == 0) {
        printf("PASS: direct x86-64 ELF64 .o suite (add_mul, sum_to, fib, gcd, dot_struct, f64_fma_like)!\n");
    }
    return fails;
}
