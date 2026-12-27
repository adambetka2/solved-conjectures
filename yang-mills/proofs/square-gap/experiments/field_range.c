#include <math.h>


typedef double Vec __attribute__((ext_vector_type(4)));
typedef struct {
    double s, r, u, t, m, e, d, f, h, ell, p, q, w;
} Grade;

static inline double sq(double x) { return x * x; }
static inline double cap(double x) { return 1. / (1. + sqrt(9. + x * x)); }
static inline double arc(double x) {
    double t = sqrt(9. + x * x);
    return 0.5 / ((3. + t) * sq(1. + t));
}
static inline double sag(double x, double b) {
    return (2. * arc(x) + arc(fmax(0.,x-b))) / 3.;
}
static inline double upper(double x) {
    return (sq(x)+240.*x+5760.)/(24.*(sq(x)+80.*x+960.));
}
static inline double lower(double x) { return 16.*(x+30.)/(sq(x)+144.*x+1920.); }
static inline double curve(double x) {
    return (sq(sq(x))+7680.*sq(x)+460800.*x+11059200.)/(2304.*sq(sq(x)+80.*x+960.));
}
static inline double minimum(double x) {
    return (76800.+1920.*x+32.*sq(x)-x*sq(x))/(4.*sq(sq(x)+144.*x+1920.));
}
static inline double sum(Vec v) { return (v.x + v.y) + (v.z + v.w); }
static inline double least(Vec v) { return fmin(fmin(v.x,v.y),fmin(v.z,v.w)); }

static inline double evaluate(const Grade *g, const double *pair, int n,
    double beta, double gap, const int c[4], const double *params) {
    const int rest[4][3] = {{1,2,3},{0,2,3},{0,1,3},{0,1,2}};
    const int first[4][4] = {{0,2,1,1},{2,0,0,0},{1,0,0,1},{2,2,1,0}};
    double a[4][4], b[4][4][4], d[4][4], wt[4], W[4], L[4][4];
    double A=0., B=0., r=-gap-2.;
    for(int i=0;i<4;i++) {
        wt[i]=g[c[i]].w;
        r+=wt[i];
        for(int j=0;j<i;j++) {
            int k=first[i][j], l=6-i-j-k;
            double m=g[c[i]].u*g[c[j]].u;
            const double *x=pair+2*(n*c[k]+c[l]), *y=pair+2*(n*c[l]+c[k]);
            d[i][j]=d[j][i]=fmin(x[0]*m+x[1],y[0]*m+y[1]);
            a[i][j]=a[j][i]=beta*g[c[i]].s*g[c[j]].s;
            A=fmax(A,a[i][j]);
            double p=g[c[i]].r*g[c[j]].r;
            b[i][j][k]=b[j][i][k]=p*g[c[k]].p+g[c[k]].q;
            b[i][j][l]=b[j][i][l]=p*g[c[l]].p+g[c[l]].q;
            B=fmax(B,fmax(b[i][j][k],b[i][j][l]));
        }
    }
    r-=2.*(A+B-A*B);
    if(r<=0.) return -10.;
    double gain[4][4]={0}, shift[4][4]={0}, bill[4];
    double rho=params[2], young=params[3], fac=young/(young-1.);
    for(int i=0;i<4;i++) {
        W[i]=sq(wt[i]);
        for(int h=0;h<3;h++) {
            int j=rest[i][h];
            W[i]+=wt[i]*wt[j]*a[i][j];
            L[i][j]=wt[i]*wt[j]*(1.-a[i][j]);
        }
        if(params[6]==1.) {
            W[i]=wt[i]*(1.+3.*A);
            for (int j=0;j<4;j++) L[i][j]=wt[i]*(1.-A);
        } else if(params[6]==2.) {
            W[i]=wt[i]*(wt[i]+A*(r+2.+gap+2.*(A+B-A*B)-wt[i]));
            for (int j=0;j<4;j++) L[i][j]=wt[i]*wt[j]*(1.-A);
        } else if(params[6]==3.) {
            W[i]=wt[i]*(1.+3.*A);
            for (int j=0;j<4;j++) L[i][j]=wt[i]*wt[j]*(1.-A);
        }
        double den=rho*(1.+3.*A);
        double r2=r+rho*(1.-A)*(1.+2.*B);
        double pscale=r/r2, qscale=(r+den+rho*(1.-A)*(1.+2.*B))/r2;
        W[i]*=pscale;
        int j=rest[i][0], k=rest[i][1], l=rest[i][2];
        double loops=d[j][k]*d[i][j]*d[i][k]+d[j][l]*d[i][j]*d[i][l]+d[k][l]*d[i][k]*d[i][l];
        bill[i]=(r*wt[i]+W[i])*(sq(a[i][j])+sq(b[i][k][j]))+r*wt[i]*sq(d[i][l])+2.*W[i]*loops;
        gain[i][j]=gain[i][k]=W[i];
        for(int h=0;h<3;h++) {
            int j=rest[i][h], k=first[i][j], l=6-i-j-k;
            bill[i]+=qscale*L[i][j]*(fac*(sq(b[i][k][j])+2.*d[k][l]*d[i][k]*d[i][l])+
                        young*(sq(b[j][k][i])+sq(d[j][l]))*sq(d[i][j]));
            gain[i][k]+=qscale*L[i][j]*fac;
        }
        for(int h=0;h<3;h++) {
            int j=rest[i][h];
            shift[i][j]=2.*gain[i][j]*d[i][j]<=gap*r?d[i][j]:0.;
        }
    }
    Vec rows[4], diag=0.;
    for(int i=0;i<4;i++) {
        rows[i]=0.;
        double x=r*(wt[i]-gap)-bill[i];
        for(int h=0;h<3;h++) {
            int j=rest[i][h];
            rows[i][j]=(gap*r-gain[i][j]*shift[i][j]-gain[j][i]*shift[j][i])*d[i][j];
            x-=gain[j][i]*sq(shift[j][i]);
        }
        diag[i]=x;
    }
    if(least(diag)<=0.) return -10.;
    Vec v=1., y;
    for(int j=0;j<4;j++) {
        Vec w={sum(rows[0]*v),sum(rows[1]*v),sum(rows[2]*v),sum(rows[3]*v)};
        y=w/diag;
        if(j!=3) v=v*.5+y;
    }
    return least(1.-y/v);
}

double range_slack(int n, const double *cuts, double beta, double l0, double l1, const double *params, int *bad,
                   double cutoff, double *all) {
    if(n<1 || n>100) return -10.;
    Grade g[n];
    double pair[n*n*2];
    double top=beta*5., T=beta*top*cap(hypot(top,beta)), U=T*top*cap(top);
    int sharp=(int)params[5];
    if(sharp) { T=beta*top*upper(sq(top)+sq(beta)); U=T*top*upper(sq(top)); }
    double gap=1.-l0-l1*sq(top*cuts[n-1])+params[4];
    for(int i=0;i<n;i++) {
        double x=top*cuts[i], y=top*cuts[i+1];
        if(y<=x) return -10.;
        Grade *p=g+i;
        p->s=sqrt(cap(fmax(0.,x-beta)));
        p->r=sqrt(cap(fmax(0.,x-T)));
        p->u=sqrt(cap(fmax(0.,x-U)));
        p->t=y*beta*cap(hypot(y,beta));
        p->m=y*cap(y);
        p->e=sag(x,beta)*sq(beta*y);
        p->d=p->e;
        p->f=sag(x,T)*sq(y);
        p->h=1.-3./(2.+hypot(2.,y+T));
        p->ell=0.;
        if(sharp) {
            p->t=y*beta*upper(sq(y)+sq(beta));
            p->m=y*upper(sq(y));
            double r=(sharp&2)?y:x;
            p->e=(2.*curve(sq(r)+((sharp&2)?sq(beta):0.))+curve(sq(fmax(0.,r-beta))))/3.*sq(y*beta);
            p->d=(sharp&32)?(2.*curve(sq(r))+curve(sq(fmax(0.,r-beta))))/3.*sq(y*beta):p->e;
            p->f=(2.*curve(sq(r))+curve(sq(fmax(0.,r-T))))/3.*sq(y);
            double el=sq(((sharp&16)?x:y)*beta)*minimum(sq(y+beta));
            p->ell=(sharp&4)?el*(1.-2.*el):0.;
            if(sharp&8) p->h=1.-3.*lower(sq(y+T));
        }
        double e=p->e*params[0], k=e+sq(e);
        if(params[7]>0){
            p->s=sqrt(upper(sq(fmax(0.,x-beta))));
            p->r=sqrt(upper(sq(fmax(0.,x-T))));
            p->u=sqrt(upper(sq(fmax(0.,x-U))));
        }
        p->p=p->t/(1.-k);
        p->q=(k+sq(k))/(1.-k);
        if(params[8]>0.){p->p=p->t; p->q=e;}
        p->w=fmin(1.,2.-(1.-l0-l1*sq(x))/gap);
    }
    for(int i=0;i<n;i++) for(int j=0;j<n;j++) {
        double *p=pair+2*(i*n+j);
        double e=(g[i].d*g[j].h-g[i].ell*((1.-g[j].h)/3.)+sq(g[i].t)*g[j].f)*params[1], k=e+sq(e);
        if(sharp&64) {
            double m=(1.-g[j].h)/3.;
            e=g[i].e*(1.-3.75*m)+sq(g[i].t)*g[j].f*params[1];
            k=e+sq(e);
        }
        p[0]=g[i].t*g[j].m/(1.-k);
        p[1]=(k+sq(k))/(1.-k);
        if(params[8]>0.){p[0]=g[i].t*g[j].m; p[1]=e;}
    }
    double v=1.;
    int c[4];
    for(c[3]=n-1;c[3]>=0;c[3]--)
    for(c[2]=c[3];c[2]>=0;c[2]--)
    for(c[1]=c[2];c[1]>=0;c[1]--)
    for(c[0]=c[1];c[0]>=0;c[0]--) {
        double z=evaluate(g,pair,n,beta,gap,c,params);
        if(all) *all++=z;
        if(z<v) {
            v=z;
            for(int i=0;i<4;i++) bad[i]=c[i];
            if(v<cutoff) return v;
        }
    }
    return v;
}
