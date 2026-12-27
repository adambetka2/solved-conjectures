#include <ymcore/ym_quat.hpp>
#include <cstring>

using namespace ymcore;

static inline double mean(double s) {
    double r = 0;
    for (int k = 38; k >= 4; k -= 2) r = s / (k + r);
    return s > 0 ? r / s : 0.25;
}

static inline Quat sample(double r, Rng &rng) {
    if (r >= 1.) return su2_kp_sample(r,rng);
    for (;;) {
        Quat u = su2_kp_sample(0.,rng);
        if (rng.uniform() <= std::exp(r*(u.a-1.))) return u;
    }
}

static inline Quat force(const Quat x[8], const Quat twist[8][8], int i) {
    Quat v = {};
    for (int j = 0; j < 8; ++j) {
        if (j / 2 != i / 2) v = qadd(v, qmul(x[j], twist[i][j]));
    }
    return v;
}

extern "C" void sample_star(const double *matrix, int burn, int n, uint64_t seed, double *out) {
    Quat x[8], d[8], twist[8][8];
    std::memcpy(twist, matrix, sizeof(twist));
    Rng rng;
    rng.seed(seed);
    for (auto &u : x) u = su2_kp_sample(0., rng);
    for (int step = -burn; step < n; ++step) {
        for (int i = 0; i < 8; ++i) {
            Quat h = force(x, twist, i);
            double r = std::sqrt(qdot(h,h));
            x[i] = r > 1e-14 ? qmul(sample(r,rng),qscale(h,1/r)) : su2_kp_sample(0.,rng);
        }
        if (step < 0) continue;
        for (int i = 0; i < 8; ++i) {
            Quat h = force(x, twist, i);
            d[i] = qsub(x[i], qscale(h,mean(qdot(h,h))));
        }
        for (int i = 0; i < 8; ++i) for (int j = 0; j < i; ++j) {
            Quat a = qmul(qconj(x[i]),x[j]);
            Quat b = qadd(qmul(qconj(d[i]),x[j]),qmul(qconj(x[i]),d[j]));
            std::memcpy(out,&a,sizeof(a));
            std::memcpy(out+112,&b,sizeof(b));
            out += 4;
        }
        out += 112;
    }
}
