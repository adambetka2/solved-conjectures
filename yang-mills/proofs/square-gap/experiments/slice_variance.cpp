#include "spatial_slice.hpp"

using namespace spatial;

namespace {

struct Obs {
    double sum=0., uniform=0., vector=0., checker=0., grad=0.;
    void add(Quat z, Quat y, double g) {
        sum+=z.a;
        uniform+=z.a*z.a;
        vector+=(qdot(z,z)-z.a*z.a)/3.;
        checker+=(qdot(y,y)-y.a*y.a)/3.;
        grad+=g;
    }
    void merge(const Obs &o) {
        sum+=o.sum; uniform+=o.uniform; vector+=o.vector; checker+=o.checker; grad+=o.grad;
    }
};

Obs sample(const Model &m, double beta, double pin, bool flux, int burn, int n, uint64_t seed) {
    Rng rng;
    rng.seed(seed);
    int edges=3*m.volume;
    std::vector<Quat> a(edges);
    for(auto &u:a) u=su2_kp_sample(0.,rng);
    Obs s;
    for(int iter=-burn;iter<n;iter++) {
        Quat z{},y{};
        double g=0.;
        for(int i=0;i<edges;i++) {
            Quat h=staple(m,a,i);
            double d=flux ? m.stripe[i] : 1;
            h=qscale(h,beta);
            h.a+=pin*d;
            a[i]=draw(h,rng);
            auto v=qscale(a[i],d);
            z=qadd(z,v);
            y=qadd(y,qscale(v,m.checker[i/3]*(1-3*(i%3==2))*0.7071067811865475244));
            g+=1.-v.a*v.a;
        }
        if(iter>=0) s.add(z,y,g);
    }
    return s;
}

}

int main(int argc,char **argv) {
    if(argc<6) {
        std::fprintf(stderr,"usage: %s even_side sweeps threads beta pin...\n",argv[0]);
        return 2;
    }
    int l=std::atoi(argv[1]), n=std::atoi(argv[2]), p=std::atoi(argv[3]);
    double b=std::atof(argv[4]);
    if(l<4 || l>64 || l%2 || n<=0 || p<1 || p>64) return 2;
    Model m(l);
    std::puts("beta pin flux magnet scalar vector staggered energy_ratio seconds");
    for(int j=5;j<argc;j++) for(int f:{0,1}) {
        auto start=std::chrono::steady_clock::now();
        double h=std::atof(argv[j]);
        std::vector<std::thread> pool;
        std::vector<Obs> pieces(p);
        for(int k=0;k<p;k++) pool.emplace_back([&,k] {
            pieces[k]=sample(m,b,h,f,120,n/p+(k<n%p),137+2*(j*p+k)+f);
        });
        for(auto &w:pool) w.join();
        Obs v;
        for(auto &o:pieces) v.merge(o);
        double total=3.*m.volume*n;
        double var=v.uniform-v.sum*v.sum/n;
        double sec=std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();
        std::printf("%.4f %.5f %d %.5f %.6f %.6f %.6f %.6f %.3f\n",b,h,f,v.sum/total,
            var/total,v.vector/total,v.checker/total,var/v.grad,sec);
        std::fflush(stdout);
    }
}
