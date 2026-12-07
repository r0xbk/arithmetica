/* Companion to arithmetica-inventory.typ (Computation 3.15, Evidence): #X(F_p) for the 24-nodal Fano
   threefold of III.12, u^2 = xy+zt, v^2 = xz+yt, w^2 = xt+yz in P^6.
   Affine cone count = sum over (x,y,z,t) of prod_j (1 + chi(q_j)), chi the Legendre symbol;
   projective count = (cone - 1)/(p - 1).
   Build and run from the repository root (about 10 seconds):
       cc -O2 -o /tmp/aic arithmetica-inventory-count.c && /tmp/aic 73 97 193 241 > results/arithmetica-inventory-count.txt */
#include <stdio.h>
#include <stdlib.h>
int main(int argc, char **argv) {
  for (int a = 1; a < argc; a++) {
    long p = atol(argv[a]);
    int *chi = malloc(p * sizeof(int));
    for (long i = 0; i < p; i++) chi[i] = -1;
    for (long i = 1; i < p; i++) chi[(i * i) % p] = 1;
    chi[0] = 0;
    long long cone = 0;
    for (long x = 0; x < p; x++) for (long y = 0; y < p; y++) for (long z = 0; z < p; z++) {
      long xy = x * y % p, xz = x * z % p, yz = y * z % p;
      for (long t = 0; t < p; t++) {
        long q1 = (xy + z * t) % p, q2 = (xz + y * t) % p, q3 = (x * t + yz) % p;
        cone += (long long)(1 + chi[q1]) * (1 + chi[q2]) * (1 + chi[q3]);
      }
    }
    long long proj = (cone - 1) / (p - 1);
    printf("%ld %lld\n", p, proj);
    fflush(stdout);
    free(chi);
  }
  return 0;
}
