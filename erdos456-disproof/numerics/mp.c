// For n <= N compute p_n (least prime = 1 mod n) and m_n (least k with n | phi(k)).
// Prints density of {n <= x : m_n == p_n} at checkpoints, plus a breakdown.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>

int main(int argc, char **argv) {
  long N = argc > 1 ? atol(argv[1]) : 100000;
  long L = argc > 2 ? atol(argv[2]) : 60000000;
  uint32_t *phi = malloc((L + 1) * sizeof(uint32_t));
  for (long i = 0; i <= L; i++) phi[i] = i;
  for (long i = 2; i <= L; i++)
    if (phi[i] == (uint32_t)i)
      for (long j = i; j <= L; j += i) phi[j] -= phi[j] / i;
  // minK[v] = least k <= L with phi(k) = v
  uint32_t *minK = malloc((L + 1) * sizeof(uint32_t));
  for (long i = 0; i <= L; i++) minK[i] = 0xFFFFFFFFu;
  for (long k = L; k >= 1; k--) minK[phi[k]] = k;
  long eq = 0, miss = 0, nqm1 = 0;
  long next = 1000;
  FILE *f = fopen("eq_list.txt", "w");
  for (long n = 1; n <= N; n++) {
    long p = -1;
    for (long v = n; v + 1 <= L; v += n)
      if (phi[v + 1] == (uint32_t)v) { p = v + 1; break; }
    if (p < 0) { miss++; continue; }
    uint32_t m = 0xFFFFFFFFu;
    for (long v = n; v <= p - 1; v += n)
      if (minK[v] < m) m = minK[v];
    if (m == (uint32_t)p) {
      eq++;
      int isq = (phi[n + 1] == (uint32_t)n);  // n+1 prime
      if (isq) nqm1++;
      fprintf(f, "%ld %ld %d\n", n, p, isq);
    }
    if (n == next) {
      printf("x=%ld  #(m=p)=%ld  density=%.4f  (n+1 prime among them: %ld; others: %.4f)  missing=%ld\n",
             n, eq, (double)eq / n, nqm1, (double)(eq - nqm1) / n, miss);
      fflush(stdout);
      next *= 2;
    }
  }
  printf("final x=%ld #(m=p)=%ld density=%.4f others=%.4f missing=%ld\n", N, eq, (double)eq / N,
         (double)(eq - nqm1) / N, miss);
  fclose(f);
  return 0;
}
