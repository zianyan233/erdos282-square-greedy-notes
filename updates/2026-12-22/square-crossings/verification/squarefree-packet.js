// Exact BigInt replay for the squarefree packet and ternary two-crossing theorem.
// No package dependencies; run with node.
let checks=0, inputs=0, slices=0, terminalAtSecond=0, nmiss=0, normRows=0, normOdd=0,
    localMissRows=0, missOdd=0, maxLag=0, balancedControls=0, torsion2=0, inherited=0, captures=0;
const A=(z,m)=>{checks++; if(!z)throw Error(m);};
const gcd=(a,b)=>{if(a<0n)a=-a;while(b){[a,b]=[b,a%b]}return a;};
const F=(a,b=1n)=>{const g=gcd(a,b);return [a/g,b/g];};
const add=([a,b],[c,d])=>F(a*d+b*c,b*d);
const sub=([a,b],[c,d])=>F(a*d-b*c,b*d);
const le=([a,b],[c,d])=>a*d<=c*b;
const sq=m=>[1n,m*m];
const gap=m=>sub(sq(m-1n),sq(m));
function isqrt(x){
  if(x<2n)return x;
  let y=1n<<BigInt(Math.ceil(x.toString(2).length/2));
  for(;;){const z=(y+x/y)>>1n;if(z>=y)return y;y=z;}
}
function nxt([a,b]){const h=isqrt(b/a);return a*h*h==b?h:h+1n;}
function exp(a,p){let e=0;while(a%p==0n){a/=p;e++;}return e;}
function factor(a){
  const P=[];
  for(let p=2n;p*p<=a;p+=p==2n?1n:2n){
    if(a%p)continue;
    let e=0;while(a%p==0n){e++;a/=p;}P.push([p,e]);
  }
  if(a>1n)P.push([a,1]);return P;
}
const trace=(a,q)=>{
  let R=[a,q],P=[0n,1n], j=-1,k=-1,D0=0n,B0=0n,d=0n,W=[ ];
  while(R[0]){
    if(W.length>12)throw Error('finite replay guard exceeded');
    const n=nxt(R),i=W.length;
    A(!W.length||W[i-1]<n,'literal increasing roots');
    A(le(sq(n),R)&&!le(sq(n-1n),R),'literal ceiling ties');
    if(j<0&&n**3n>=q){j=i;D0=R[1];B0=P[1];}
    else if(j>=0&&k<0&&n**3n>=d)k=i;
    R=sub(R,sq(n));P=add(P,sq(n));W.push(n);
    if(j==i)d=R[1];
    if(k>=0)break;
  }
  return {j,k,D0,B0,d,W,R};
};
function split(q,ps,Z) {
  const {j,D0,B0,d,W}=Z,n=W[j],S=gcd(q,B0),C=gcd(q/S,n),T=q/(S*C);
  const H=gcd(D0,n*n),L=D0/H;
  A(S*C*T==q&&gcd(S,C*T)==1n&&gcd(C,T)==1n,'squarefree packet');
  A((q/S*B0)%D0==0n&&H%C==0n&&(T*B0)%L==0n,'literal L divides T B0');
  A((n*n*L)%d==0n,'outgoing denominator divides lcm');
  for(const p of ps){
    if(T%p==0n){A(exp(D0,p)==1&&exp(d,p)==1,'exact surviving simple power');inherited++;}
    if(C%p==0n){A(exp(D0,p)==1&&exp(d,p)==2*exp(n,p),'captured exact exponent');captures++;}
  }
  if(Z.k<0){
    nmiss++;A(Z.R[0]==0n,'actual missed second is finite in replay');
    if(W.length-j-1==2){
      const u=W[j+1],v=W[j+2],G=gcd(u,v),a0=u/G,b0=v/G,del=gcd(a0*a0+b0*b0,G*G);
      const Gamma=G*G*del;
      A(d*Gamma==u*u*v*v&&(Gamma%T**3n)==0n,'whole actual packet');
      A(v**3n<d&&v*Gamma<u*u&&n**19n<4n**15n*L**4n&&Gamma**19n<2n**32n*L**3n,'actual missed envelope');
      A(T**54n<2n**32n*B0**3n&&n**27n<2n**46n*B0**6n&&v**6n<2n**8n*B0**3n,'integer consequences');
    }
  }
}
const list=[2n,3n,5n,7n,11n,13n,17n,19n,23n,29n,31n,37n];
for(let i=0;i<list.length;i++)for(let j=0;j<i;j++)for(let k=0;k<j;k++){
  const primes=[list[i],list[j],list[k]],q=primes.reduce((a,b)=>a*b,1n);
  if(q>15000n)continue;
  slices++;A(primes[0]**3n>q,'largest strict before threshold');
  for(let a=q/16n+1n;9n*a<q;a++){
    if(gcd(a,q)!=1n)continue;inputs++;
    const Z=trace(a,q);
    A(Z.j>=0&&Z.d>1n&&exp(Z.D0,primes[0])==1,'prime forces positive first crossing');
    split(q,primes,Z);
    if(Z.k>=0){maxLag=Math.max(maxLag,Z.k-Z.j);if(!Z.R[0])terminalAtSecond++;}
  }
}
for(const pp of [[11n,13n,17n,19n],[17n,19n,23n,29n],[23n,29n,31n,37n],[29n,31n,37n,41n]]){
 const q=pp.reduce((a,b)=>a*b,1n);
 for(let a=3n*q/35n,j=0;j<13;j++,a++){
   if(gcd(a,q)!=1n)continue;
   const Z=trace(a,q);balancedControls++;
   A(Z.j>=0&&Z.d>1n&&Z.k>=0,'balanced four-prime control');
   split(q,pp,Z);
 }
}
for(let u=5n;u<=96n;u++)for(let v=u+1n;v<=u*4n;v++){
  const R=add(sq(u),sq(v)),G=gcd(u,v),s=u/G,t=v/G,delta=gcd(s*s+t*t,G*G),Gamma=G*G*delta;
  normRows++;A(R[1]*Gamma==u*u*v*v,'norm identity');
  A(v**3n!=R[1],'no cubic equality at larger root of primitive two-tail');
  const missed=!le(gap(u),sq(v))&&v**3n<R[1];
  for(const [p,e] of factor(R[1]))if(e&1){
    normOdd++;if(missed)missOdd++;A(exp(u,p)==exp(v,p)&&exp(Gamma,p)>=e+2,'odd retained exact maximum');if(p==2n)torsion2++;
  }
  if(!missed)continue;
  localMissRows++;A(nxt(R)==u&&nxt(sub(R,sq(u)))==v,'local native greedy pair'); 
  A(v*Gamma<u*u&&Gamma**9n<2n**12n*R[1],'strict envelope');
}
const one=trace(3279874001n,52477963520n);
A(one.j==1&&one.k==3&&one.R[0]==0n&&one.W[3]==1639424120n,'genuine later crossing may terminate there');
const dy=trace(4097n,65536n);
A(dy.j==1&&dy.k==-1&&dy.R[0]==0n,'first-terminal even-exponent control');
const tie=F(41n,40n**3n);
A(nxt(tie)==40n&&tie[1]==40n**3n&&sub(tie,sq(40n))[0]==1n,'real cubic threshold equality counts');
A(3n**7n>16n*2n**7n&&30000n<2n**15n,'exact prefix constants');
for(let t=0n;t<80n;t++)A(3000n*2n**t>=16n*(113n+7n*t),'effective growth envelope induction');
A(9000n*3n*27n>62n*32n&&9000n*21n*27n>16n*96n&&9000n>608n&&9000n>96n&&3000n*17n>57n*4n,'bit thresholds');
const ratEq=(a,b)=>le(a,b)&&le(b,a);
const mul=([a,b],[c,d])=>F(a*c,b*d);
A(ratEq(mul(F(19n,18n),F(4n,19n)),F(2n,9n))&&ratEq(mul(F(19n,18n),F(9n,19n)),F(1n,2n)),'power of B0');
A(ratEq(add(F(30n,19n),mul(F(16n,27n),F(4n,19n))),F(46n,27n))&&ratEq(add(F(20n,19n),mul(F(16n,27n),F(9n,19n))),F(4n,3n)),'exact powers of 2');
A(ratEq(sub([1n,1n],mul(F(33n,16n),F(5n,18n))),F(41n,96n))&&ratEq(sub(F(7n,16n),mul(F(33n,16n),F(4n,19n))),F(1n,304n)),'strict support margins');
console.log(JSON.stringify({checks,inputs,slices,terminalAtSecond,nmiss,maxLag,normRows,
    localMissRows,normOdd,missOdd,torsion2,balancedControls,inherited,captures}));
