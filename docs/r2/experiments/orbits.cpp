// Exact rational computations for 1/q, q in {2,3,5,7}. No floating-point arithmetic.
#include <gmpxx.h>
#include <cassert>
#include <iostream>
#include <algorithm>
#include <string>
using Z = mpz_class;
static size_t bits(const Z& x) { return mpz_sizeinbase(x.get_mpz_t(),2); }
static Z square(const Z& x) { return x*x; }
static Z remove_square(const Z& g, const Z& t) {
    Z h=gcd(g,t), d=1;
    if(h==1) return d;
    // Only common primes can cancel. Fully factor h by trial division, abort
    // on unexpectedly large work rather than presuming primality.
    auto factor=[&](Z p){
        Z f=g, u=t;
        while (f%p==0 && u%(p*p)==0) {d*=p; f/=p; u/=(p*p);}
        while (h%p==0) h/=p;
    };
    for(unsigned long j=2;j*j<=h;++j){
        assert(j<10000000);
        if(h%j==0) factor(j);
    }
    if(h>1) factor(h);
    assert(h==1 && g%d==0 && t%(d*d)==0);
    return d;
}
int main(int argc,char**argv){
    int steps=argc==2?std::stoi(argv[1]):40;
    std::cout<<"q,i,n_bits,a_bits,M_bits,g,d,n_mod_1000000007,gap_ok,overlap_ok,num_nondecr,nonterminal\n";
    for(unsigned long q: {2UL,3UL,5UL,7UL}){
        Z a=q, M=q, last=0;
        for(int i=0;i<steps;++i){
            Z M2=square(M), threshold=(M2-1)/a;
            Z n=sqrt(threshold)+1;
            if(last>=n) n=last+1;
            assert(a*square(n)>=M2);
            assert(n==last+1 || a*square(n-1)<M2);
            Z g=gcd(n,M), e=n/g, m=M/g;
            Z t=a*square(e)-square(m);
            bool positive=t>0;
            Z d=positive?remove_square(g,t):Z(1);
            Z b=t/square(d);
            bool gap=square(t*square(g))>=n*square(a);
            bool overlap=square(square(square(g)))<=n;
            std::cout<<q<<','<<i<<','<<bits(n)<<','<<bits(a)<<','<<bits(M)<<','<<g<<','<<d<<','
                     <<n%1000000007<<','<<gap<<','<<overlap<<','<<(b>=a)<<','<<positive<<std::endl;
            if(!positive) break;
            assert(M%d==0 && b>0);
            M=(M/d)*e; a=b; last=n;
        }
    }
}
