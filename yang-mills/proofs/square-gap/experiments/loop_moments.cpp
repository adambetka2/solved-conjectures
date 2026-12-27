#define ACCELERATE_NEW_LAPACK
#include <Accelerate/Accelerate.h>
#include "spatial_slice.hpp"

using namespace spatial;

namespace {

constexpr int rank = 240;
constexpr int count = 192;
constexpr int batch = 256;
using Matrix = std::array<double,rank*rank>;
using Column = std::array<double,rank>;

struct Loop { int e,f,g,h; };

struct Basis {
    Model m{4};
    std::array<Loop,rank> list;
    Basis() {
        int p=0;
        for(int i=0;i<count;i++) {
            for(int j:{0,2}) {
                auto r=m.paths[i][j];
                if(i%3<r[0]%3) list[p++]={i,r[2],r[1],r[0]};
            }
        }
        if(p!=count) std::abort();
        for(int k=0,d=1;k<3;k++,d*=4)
            for(int x=0;x<64;x++) if((x/d)%4==0) {
                int i=3*x+k;
                list[p++]={i,i+3*d,i+6*d,i+9*d};
            }
        if(p!=rank) std::abort();
    }

    void evaluate(const std::vector<Quat> &a,double *row) const {
        for(int i=0;i<count;i++) {
            auto [u,v,w,x]=list[i];
            row[i]=2*qdot(qmul(a[u],a[v]),qmul(a[x],a[w]));
        }
        for(int i=count;i<rank;i++) {
            auto [u,v,w,x]=list[i];
            row[i]=2*qdot(qmul(a[u],a[v]),qconj(qmul(a[w],a[x])));
        }
    }
};

struct Batch {
    Matrix raw{};
    Column sums{};

    void merge(const Batch &b) {
        for(int i=0;i<rank*rank;i++) raw[i]+=b.raw[i];
        for(int i=0;i<rank;i++) sums[i]+=b.sums[i];
    }

    void run(const Basis &F,int samples,double beta,uint64_t seed) {
        Rng rng;
        rng.seed(seed);
        std::vector<Quat> a(count);
        for(auto &q:a) q=su2_kp_sample(0.,rng);
        std::vector<double> buf(batch*rank);
        int n=0;
        for(int t=-160;t<samples;t++) {
            for(int i=0;i<count;i++) a[i]=draw(qscale(staple(F.m,a,i),beta),rng);
            if(t<0) continue;
            auto p=buf.data()+(n++)*rank;
            F.evaluate(a,p);
            for(int i=0;i<rank;i++) sums[i]+=p[i];
            if(n==batch || t+1==samples) {
                cblas_dsyrk(CblasRowMajor,CblasUpper,CblasTrans,rank,n,1.,buf.data(),rank,1.,raw.data(),rank);
                n=0;
            }
        }
    }
};

double cubic(const Matrix &m) {
    Matrix y;
    cblas_dgemm(CblasRowMajor,CblasNoTrans,CblasNoTrans,rank,rank,rank,1.,m.data(),rank,m.data(),rank,0.,y.data(),rank);
    return cblas_ddot(rank*rank,y.data(),1,m.data(),1);
}

double bessel(int n,double beta) {
    double z=1.,s=1.;
    for(int k=1;k<40;k++) {
        z*=beta*beta/(4.*k*(n+k));
        s+=z;
        if(z<1.e-18) break;
    }
    return s;
}

void check(const Basis &F,int n,int jobs,double beta,int offset) {
    auto st=std::chrono::steady_clock::now();
    std::vector<Batch> blocks(jobs);
    std::vector<std::thread> pool;
    for(int i=0;i<jobs;i++) pool.emplace_back([&,i]{
        blocks[i].run(F,n/jobs+(i<n%jobs),beta,4937+offset*839+i);
    });
    for(auto &w:pool) w.join();
    for(int i=1;i<jobs;i++) blocks[0].merge(blocks[i]);
    Matrix &a=blocks[0].raw;
    double avg=0.;
    for(int i=0;i<count;i++) avg+=blocks[0].sums[i];
    avg/=n*1.*count;
    for(int i=0;i<rank;i++)
        for(int j=i;j<rank;j++) {
            double x=a[i*rank+j]/n;
            a[j*rank+i]=a[i*rank+j]=x;
        }
    double u=beta*.25*bessel(2,beta)/bessel(1,beta);
    double r=std::pow(u,4);
    double base=1.+count*r*avg*avg;
    double tr=cubic(a),diag=0.,ss=0.;
    for(int i=0;i<rank;i++)
        for(int j=0;j<rank;j++) {
            double &x=a[i*rank+j];
            if(i<count && j<count) x-=avg*avg;
            if(i==j) diag+=x;
            ss+=x*x;
        }
    double cc=cubic(a);
    double sec=std::chrono::duration<double>(std::chrono::steady_clock::now()-st).count();
    std::printf("%.4f %.6f %.6f %.6f %.4f %.4f %.4f %.5g %.5g %.3f\n",beta,u,avg/2.,base,diag,ss,cc,tr*std::pow(r/base,3),cc*std::pow(r/base,3),sec);
    std::fflush(stdout);
}

}

int main(int argc,char **argv) {
    if(argc<4) {
        std::fprintf(stderr,"usage: %s samples threads beta...\n",argv[0]);
        return 2;
    }
    int n=std::atoi(argv[1]),jobs=std::atoi(argv[2]);
    if(jobs<1 || jobs>64 || n<jobs || n>1000000000) return 2;
    Basis F;
    std::puts("beta mean_kernel mean_slice trial trace square cube raw_ratio centered_ratio seconds");
    for(int i=3;i<argc;i++) {
        double b=std::atof(argv[i]);
        if(!(b>=0 && b<=5)) return 2;
        check(F,n,jobs,b,i);
    }
}
