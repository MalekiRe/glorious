#include <stdio.h>
#include <stdint.h>
#include <math.h>

extern int64_t add_mul(int64_t a, int64_t b, int64_t c);
extern int64_t sum_to(int64_t n);
extern int64_t fib(int64_t n);
extern int64_t gcd(int64_t a, int64_t b);
extern int64_t dot_struct(int64_t x1, int64_t y1, int64_t x2, int64_t y2);
extern double f64_fma_like(double a, double b, double c);
extern int64_t licm_loop(int64_t a, int64_t b, int64_t n);
extern int64_t cycle_swap(int64_t a0, int64_t b0, int64_t c0, int64_t n);
extern int64_t high_pressure_calls(int64_t x);
extern double f64_hypot(double a, double b);
extern double fp_across_call(double a, double b, int64_t n);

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
    if (licm_loop(4, 5, 10) != 1155) { printf("FAIL licm=%ld\n", (long)licm_loop(4,5,10)); fails++; }
    if (cycle_swap(1, 2, 3, 7) != 231) { printf("FAIL cycle=%ld\n", (long)cycle_swap(1,2,3,7)); fails++; }
    if (cycle_swap(1, 2, 3, 6) != 123) { printf("FAIL cycle6=%ld\n", (long)cycle_swap(1,2,3,6)); fails++; }
    if (high_pressure_calls(8) != 155) { printf("FAIL hp=%ld\n", (long)high_pressure_calls(8)); fails++; }
    double hv = f64_hypot(3.0, 4.0);
    if (fabs(hv - 5.0) > 1e-12) { printf("FAIL hypot=%f\n", hv); fails++; }
    double av = fp_across_call(2.5, 4.0, 10);
    if (fabs(av - 71.5) > 1e-12) { printf("FAIL fp_call=%f\n", av); fails++; }
    if (fails == 0) {
        printf("PASS: direct x86-64 ELF64 .o suite (12 tests: loops, LICM, cycle-swap, spills, calls, sqrtsd, FP-across-call)!\n");
    }
    return fails;
}
