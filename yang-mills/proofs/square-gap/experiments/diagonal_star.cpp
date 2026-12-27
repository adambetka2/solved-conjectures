#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <vector>

namespace {

constexpr int limit = 30;
using Ports = std::array<int, 4>;
using Faces = std::array<int, 6>;
using Series = std::array<double, limit + 1>;

struct Vertex {
    int radical;
    std::vector<double> cache;
    Series divide{};

    explicit Vertex(int top) : radical(top + 1), cache(radical * radical * radical * radical, -1) {
        divide[0] = 1.;
        for (int k = 1; k <= top; ++k)
            divide[k] = 2. * divide[k - 1] / (k + 1);
    }

    int index(const Ports &d) const {
        return ((d[0] * radical + d[1]) * radical + d[2]) * radical + d[3];
    }

    double pair(Ports d) {
        auto &v = cache[index(d)];
        if (v >= 0.) return v;
        int n = d[0] + d[1] + d[2] + d[3];
        if (n == 0) return v = 1.;
        if ((n & 1) || 2 * *std::max_element(d.begin(), d.end()) > n)
            return v = 0.;
        int i = 0;
        while (!d[i]) ++i;
        --d[i];
        double sum = 0.;
        for (int j = i + 1; j < 4; ++j) {
            if (!d[j]) continue;
            --d[j];
            sum += (d[j] + 1) * pair(d);
            ++d[j];
        }
        return v = sum;
    }

    double charge(int m, int i, int j, int k) {
        int n = m + i + j + k;
        if (n & 1) return 0.;
        return divide[n / 2] * pair({m, i, j, k});
    }
};

double ratio(int k, double x) {
    double term = 1., s = 1.;
    for (int j = 1; j < 80; ++j) {
        term *= x * x / (4. * j * (j + k));
        s += term;
        if (term < 1e-17 * s) break;
    }
    return s;
}

Series weights(double beta) {
    Series a{};
    double z = ratio(1, beta);
    double c = 1.;
    a[0] = 1.;
    for (int n = 1; n <= limit; ++n) {
        c *= beta / (4. * n);
        a[n] = c * ratio(n + 1, beta) / z;
    }
    return a;
}

struct Counts { double sum, total, scan; };

Counts score(Vertex &v, const Series &w, const Ports &m, int n, int level, double bias) {
    Series a = w, bill{};
    for (int k = 1; k <= n; ++k) a[k] *= std::pow(bias, k);
    int scanned = 0;
    for (int x = 0; x <= level; ++x)
    for (int y = 0; y <= std::min(n-x, level); ++y)
    for (int z = (x+y+m[0])&1; z <= std::min(n-x-y, level); z+=2) {
        double c = v.charge(m[0],x,y,z);
        if (!c) continue;
        c *= a[x] * a[y] * a[z];
        int t = n-x-y-z;
        for (int p = 0; p <= std::min(t,level); ++p)
        for (int q = (x+p+m[1])&1; q <= std::min(t-p,level); q+=2) {
            double b = v.charge(m[1],x,p,q);
            if (!b) continue;
            b *= c * a[p] * a[q];
            for (int r = (y+p+m[2])&1; r <= std::min(t-p-q,level); r+=2) {
                ++scanned;
                double u = v.charge(m[2],y,p,r) * v.charge(m[3],z,q,r);
                bill[n-t+p+q+r] += b * a[r] * u;
            }
        }
    }
    double s = 0., length = 0.;
    for (int k=1; k <= n; ++k) {
        s += bill[k];
        length += k * bill[k];
    }
    return {s, length, static_cast<double>(scanned)};
}

}

int main(int argc, char **argv) {
    int n = argc > 1 ? std::atoi(argv[1]) : 16;
    double bias = argc > 2 ? std::atof(argv[2]) : 1.;
    if (n < 4 || n > limit || !(bias > 0) || argc < 4) {
        std::fprintf(stderr, "usage: %s max_degree weight_factor beta...\n",argv[0]);
        return 2;
    }
    const auto start = std::chrono::steady_clock::now();
    Vertex v(n);
    const Ports tests[] = {{0,0,0,0},{1,1,0,0},{1,1,1,1},{2,0,0,0},
                            {2,1,1,0},{2,2,0,0},{2,2,2,2},{3,1,0,0},{4,0,0,0}};
    std::printf("beta first | m=0000 1100 1111 2000 2110 2200 2222 3100 4000\n");
    long scans = 0;
    for (int j=3; j<argc; ++j) {
        double beta=std::atof(argv[j]);
        if (!(beta>=0 && beta<=4)) return 2;
        auto w=weights(beta);
        std::printf("%.4f %.6f",beta,w[1]);
        for (auto m: tests) {
            Counts c=score(v,w,m,n,n,bias);
            std::printf(" %.6f",c.sum);
            scans += static_cast<long>(c.scan);
        }
        std::printf("\n");
    }
    double ms=std::chrono::duration<double,std::milli>(std::chrono::steady_clock::now()-start).count();
    std::fprintf(stderr,"%ld terms, %.2f ms. Truncated numerical screen.\n",scans,ms);
}
