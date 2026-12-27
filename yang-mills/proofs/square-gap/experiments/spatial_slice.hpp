#pragma once
#include <ymcore/ym_quat.hpp>
#include <array>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <thread>
#include <vector>

using namespace ymcore;

namespace spatial {

using Paths = std::array<std::array<int, 3>, 4>;

struct Model {
    int side, volume;
    std::vector<Paths> paths;
    std::vector<int> stripe, checker;
    explicit Model(int l) : side(l), volume(l*l*l), paths(3*volume), stripe(3*volume), checker(volume) {
        const int stride[] = {1, l, l*l};
        auto shift = [l,&stride](int x,int m,int d) {
            return x + stride[m]*(d+l*((x/stride[m]%l+d<0)-(x/stride[m]%l+d>=l)));
        };
        for (int x=0;x<volume;x++) {
            int parity=0;
            for (int m=0;m<3;m++) {
                int i=3*x+m;
                stripe[i]=1-2*(parity&1);
                parity+=x/stride[m]%l;
                int k=0;
                for (int n=0;n<3;n++) if (m!=n) {
                    paths[i][k++]={3*x+n,3*shift(x,n,1)+m,3*shift(x,m,1)+n};
                    int y=shift(x,n,-1);
                    paths[i][k++]={3*y+n,3*y+m,3*shift(y,m,1)+n};
                }
            }
            checker[x]=1-2*(parity&1);
        }
    }
};

inline Quat draw(Quat v, Rng &rng) {
    double r=std::sqrt(qdot(v,v));
    if(r>=2.) return qmul(su2_kp_sample(r,rng),qscale(v,1./r));
    for(;;) {
        Quat u=su2_kp_sample(0.,rng);
        if(rng.uniform() < std::exp(qdot(u,v)-r)) return u;
    }
}

inline Quat staple(const Model &m, const std::vector<Quat> &a, int i) {
    auto &w=m.paths[i];
    Quat h{};
    for(int j:{0,2}) {
        auto p=w[j],q=w[j+1];
        auto f=qmul(qmul(a[p[0]],a[p[1]]),qconj(a[p[2]]));
        auto b=qmul(qmul(qconj(a[q[0]]),a[q[1]]),a[q[2]]);
        h=qadd(h,qadd(f,b));
    }
    return h;
}

}
