#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

typedef struct { double a[4]; } Quat;

static uint64_t state[4];
static int size[4], volume;
static int *ahead[4], *behind[4];
static Quat *link;

static inline uint64_t turn(uint64_t x, int k) { return (x << k) | (x >> (64 - k)); }

static double uniform(void) {
    uint64_t r = turn(state[1] * 5, 7) * 9, t = state[1] << 17;
    state[2] ^= state[0]; state[3] ^= state[1]; state[1] ^= state[2]; state[0] ^= state[3];
    state[2] ^= t; state[3] = turn(state[3], 45);
    return ((r >> 11) + 0.5) / 9007199254740992.0;
}

static inline Quat mul(Quat p, Quat q) {
    return (Quat){{p.a[0]*q.a[0] - p.a[1]*q.a[1] - p.a[2]*q.a[2] - p.a[3]*q.a[3],
                   p.a[0]*q.a[1] + p.a[1]*q.a[0] + p.a[2]*q.a[3] - p.a[3]*q.a[2],
                   p.a[0]*q.a[2] - p.a[1]*q.a[3] + p.a[2]*q.a[0] + p.a[3]*q.a[1],
                   p.a[0]*q.a[3] + p.a[1]*q.a[2] - p.a[2]*q.a[1] + p.a[3]*q.a[0]}};
}

static inline Quat inv(Quat p) { return (Quat){{p.a[0], -p.a[1], -p.a[2], -p.a[3]}}; }

static int site(const int *x) { return ((x[0]*size[1] + x[1])*size[2] + x[2])*size[3] + x[3]; }

static Quat staples(int i, int m) {
    Quat k = {{0, 0, 0, 0}};
    for (int n = 0; n < 4; n++) if (n != m) {
        int d = behind[n][i];
        Quat p = mul(mul(link[4*ahead[m][i] + n], inv(link[4*ahead[n][i] + m])), inv(link[4*i + n]));
        Quat q = mul(mul(inv(link[4*ahead[m][d] + n]), inv(link[4*d + m])), link[4*d + n]);
        for (int j = 0; j < 4; j++) k.a[j] += p.a[j] + q.a[j];
    }
    return k;
}

static Quat draw(double strength) {
    double c;
    for (;;) {
        double u = cos(2*M_PI*uniform());
        double d = -(log(uniform())*u*u + log(uniform())) / strength, w = uniform();
        if (w*w <= 1 - d/2) { c = 1 - d; break; }
    }
    double angle = 2*M_PI*uniform(), z = 2*uniform() - 1, r = sqrt(fmax(0, 1 - c*c)), s = sqrt(1 - z*z);
    return (Quat){{c, r*s*cos(angle), r*s*sin(angle), r*z}};
}

static void sweep(double beta, int reflect) {
    for (int m = 0; m < 4; m++) for (int i = 0; i < volume; i++) {
        Quat k = staples(i, m), *u = &link[4*i + m];
        double r = sqrt(k.a[0]*k.a[0] + k.a[1]*k.a[1] + k.a[2]*k.a[2] + k.a[3]*k.a[3]);
        if (r < 1e-12) continue;
        for (int j = 0; j < 4; j++) k.a[j] /= r;
        Quat g = reflect ? inv(mul(mul(k, *u), k)) : mul(draw(beta*r), inv(k));
        double n = 0;
        for (int j = 0; j < 4; j++) n += g.a[j]*g.a[j];
        for (int j = 0; j < 4; j++) u->a[j] = g.a[j]/sqrt(n);
    }
}

static double plaquettes(void) {
    double e = 0;
    for (int i = 0; i < volume; i++) for (int m = 0; m < 4; m++) for (int n = m + 1; n < 4; n++)
        e += mul(mul(link[4*i + m], link[4*ahead[m][i] + n]),
                 mul(inv(link[4*ahead[n][i] + m]), inv(link[4*i + n]))).a[0];
    return e;
}

int main(int argc, char **argv) {
    if (argc != 7) { fprintf(stderr, "side time beta warmup sweeps seed\n"); return 1; }
    int side = atoi(argv[1]), warmup = atoi(argv[4]), sweeps = atoi(argv[5]), bins = 20;
    double beta = atof(argv[3]), sum = 0, square = 0;
    uint64_t z = strtoull(argv[6], 0, 10)*7919 + (uint64_t)(beta*1e6)*31 + side*1009 + atoi(argv[2]);
    for (int i = 0; i < 4; i++) {
        uint64_t y = (z += 0x9e3779b97f4a7c15ull);
        y = (y ^ (y >> 30))*0xbf58476d1ce4e5b9ull; y = (y ^ (y >> 27))*0x94d049bb133111ebull; state[i] = y ^ (y >> 31);
    }
    size[0] = size[1] = size[2] = side; size[3] = atoi(argv[2]);
    volume = side*side*side*size[3];
    link = malloc(4*volume*sizeof(Quat));
    for (int m = 0; m < 4; m++) { ahead[m] = malloc(volume*sizeof(int)); behind[m] = malloc(volume*sizeof(int)); }
    int x[4];
    for (x[0] = 0; x[0] < side; x[0]++) for (x[1] = 0; x[1] < side; x[1]++)
        for (x[2] = 0; x[2] < side; x[2]++) for (x[3] = 0; x[3] < size[3]; x[3]++) {
            int i = site(x);
            for (int m = 0; m < 4; m++) {
                int o = x[m];
                x[m] = (o + 1) % size[m]; ahead[m][i] = site(x);
                x[m] = (o + size[m] - 1) % size[m]; behind[m][i] = site(x);
                x[m] = o;
            }
        }
    for (int i = 0; i < 4*volume; i++) link[i] = (Quat){{1, 0, 0, 0}};
    for (int s = 0; s < warmup; s++) for (int o = 0; o < 3; o++) sweep(beta, o);
    for (int b = 0; b < bins; b++) {
        double mean = 0;
        for (int s = 0; s < sweeps/bins; s++) { for (int o = 0; o < 3; o++) sweep(beta, o); mean += plaquettes(); }
        mean /= sweeps/bins; sum += mean; square += mean*mean;
    }
    double average = sum/bins;
    printf("%d %d %.4f %.6f %.6f\n", side, size[3], beta, average, sqrt((square/bins - average*average)/(bins - 1)));
    return 0;
}
