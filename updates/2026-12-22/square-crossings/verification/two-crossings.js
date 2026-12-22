// Independent bounded exact-BigInt replay; run with node. No modules or dependencies.
console.log(JSON.stringify((()=>{

const g=(a,b)=>{if(a<0n)a=-a;if(b<0n)b=-b;while(b){[a,b]=[b,a%b]}return a};
const f=(a,b=1n)=>{const t=g(a,b);return [a/t,b/t]};
const add=([a,b],[c,d])=>f(a*d+b*c,b*d);
const sub=([a,b],[c,d])=>f(a*d-b*c,b*d);
const cmp=([a,b],[c,d])=>a*d-b*c;
const sq=x=>1n*x*x;
const unit=x=>[1n,sq(x)];
const rt=(z,e)=>{if(z<2n)return z;let a=1n,b=1n<<BigInt(Math.ceil(z.toString(2).length/Number(e)));while(a<b){const h=(a+b+1n)>>1n;if(h**e<=z)a=h;else b=h-1n}return a};
const ceilrt=(z,e)=>{const h=rt(z,e);return h**e==z?h:h+1n};
function nxt([a,b]){let h=rt(b/a,2n);if(a*h*h<b)h++;return h}
const trace=(a,q,max=40)=>{let R=[a,q],D=null,first=-1,second=-1,old=null, W=[],ds=[];for(let j=0;j<max&&R[0];j++){let n=nxt(R);if(first<0&&n**3n>=q){first=j;old=R;}else if(first>=0&&second<0&&n**3n>=D)second=j;
R=sub(R,unit(n));W.push(n);ds.push(R[1]);if(first==j)D=R[1];if(second>=0)break;}return {W,D,old,R,first,second,ds}};


let checks=0, parents=0, fibers=0, inputs=0, intervals=0, inverse=0, splits=0, norms=0;
const A=(v,msg)=>{checks++;if(!v)throw Error(msg)};
const lt=(x,y)=>cmp(x,y)<0n, min=(x,y)=>lt(x,y)?x:y, max=(x,y)=>lt(x,y)?y:x;
const gap=n=>sub(unit(n-1n),unit(n));
const lo=[1n,16n],hi=[1n,9n], w0=sub(hi,lo);
const mod=(x,m)=>((x%m)+m)%m;
const fl=(x,m)=>(x-mod(x,m))/m, ce=(x,m)=>-fl(-x,m);
function eg(x,y){let a=1n,b=0n;while(y){const t=x/y;[x,y]=[y,x%y];[a,b]=[b,a-b*t]}return a}
function fs(x){const S=[];for(let p=2n;p*p<=x;p+=(p==2n?1n:2n)){if(x%p)continue;let e=0;while(x%p==0n){x/=p;e++}S.push([p,e])}if(x>1n)S.push([x,1]);return S}
const exp=(x,p)=>{let e=0;while(x%p==0n){x/=p;e++}return e};
function divs(S){let D=[1n];for(const [p,e] of S){const O=D.slice();let t=1n;for(let h=1;h<=e;h++){t*=p;for(const d of O)D.push(d*t)}}return D}
function countAP(L,R,z,h){return fl(R-z,h)-fl(L-1n-z,h)}
function ninterval(P,U,q){return [fl(P[0]*q,P[1])+1n,ce(U[0]*q,U[1])-1n]}
function count0(P,U,q,F){if(cmp(P,U)>=0n)return 0n;const [L,R]=ninterval(P,U,q);if(R<L)return 0n;
function go(i,d){if(i==F.length)return countAP(L,R,0n,d);return go(i+1,d)-go(i+1,d*F[i][0])}
return go(0,1n)
}
function fiber(P,q,h){
  const [A0,B0]=P,H=g(q,B0),M=B0/H,Q=q/H;
  if(g(h,M*Q)!=1n)return null;
  const z=mod(eg(M,h)*A0*Q,h), b=(z*M-A0*Q)/h, d=q*M/h;
  return {z,b,d,h,M};
}
function local(F,q,fd){
  const {z,b,h,M,d}=fd,S=[];
  for(const [p,e] of F){
    let bad=[];
    if(h%p){
      bad.push(mod(-z*eg(h,p),p));
    }
    if(d%p==0n&&M%p) {
      const t=mod(-b*eg(M,p),p);
      if(!bad.includes(t))bad.push(t);
    }
    for(let t=0n;p<=23n&&t<p;t++)
      A(bad.includes(t)==((z+h*t)%p==0n||(d%p==0n&&(b+M*t)%p==0n)),'local classes');
    if(bad.length)S.push([p,bad]);
  }
  return S;
}
function cnt(L,R,closed,fd,ps){
 const {b,d,M}=fd;
 if(!lt(L,R))return 0n;
 const x=L[0]*d-b*L[1], X=L[1]*M, y=R[0]*d-b*R[1], Y=R[1]*M;
 const J=closed?ce(x,X):fl(x,X)+1n,K=ce(y,Y)-1n;
 if(K<J)return 0n;
 const walk=(i,z,h)=>{if(i==ps.length)return countAP(J,K,z,h);
  const [p,ts]=ps[i];let s=walk(i+1,z,h);
  for(const t of ts)s-=walk(i+1,z+h*mod((t-z)*eg(h,p),p),h*p);
  return s;
 };
 return walk(0,0n,1n);
}
function invPairs(fd,P,U,n,q,ps){
 let found=0;
 const {d,b:b0,M,z,h}=fd;
 const ob=fd.M*g(q,P[1]);
 const primes=new Set([...fs(q),...fs(ob)].map(x=>x[0])); // bounded tests only
 const small=divs([...primes].map(p=>[p,Math.floor(exp(d,p)/2)]));
 for(const s of small)for(const t of small){
   if(s>=t||g(s,t)!=1n||d%(s*s*t*t))continue;
   const N=s*s+t*t;
   for(const delta of divs(fs(N))){
     inverse++;
     const W=d/(s*s*t*t)*delta,G=rt(W,2n);
     if(G*G!=W||g(N,W)!=delta)continue;
     const b=N/delta,u=G*s,v=G*t;
     A(cmp(add(unit(u),unit(v)),[b,d])==0n,'pair parametrization');
     if((b-b0)%M)continue;
     const j=(b-b0)/M,a=z+h*j;
     if(g(a,q)!=1n||g(b,d)!=1n||!lt([b,d],U))continue;
     if(u<=n||!lt(unit(v),gap(u)))continue;
     const T=trace(a,q);
     A(T.W[T.first+1]==u&&T.W[T.first+2]==v,'literal inverse');
     if(v**3n<d){found++;A(T.second<0&&T.R[0]==0n,'whole missed pair');}
   }
 }
 return found;
}
function consume(q,wp,P,U,n,F,h,out,bands){
 const fd=fiber(P,q,h);if(!fd)return;
 const ps=local(F,q,fd),want=cnt([0n,1n],U,false,fd,ps);
 if(!want)return;
 fibers++;out.first+=Number(want);
 for(const [K,t] of bands.entries()){
   const D=ceilrt(fd.d,3n),mstar=D>n+1n?D:n+1n;
   let best=0n;
   const rec=(Sub,B,i,tail)=>{
     let h=mstar;
     let k=t==0n?null:mstar+t-1n;
     const left=k==null?Sub:add(Sub,unit(k)),right=add(Sub,min(B,unit(h-1n)));
     best+=cnt(left,right,k!=null,fd,ps); intervals++;
     if(i==9)throw Error('finite replay exceeded test guard');
     let start=nxt(B);
     if(start<=tail)start=tail+1n;
     for(let u=start;u<D;u++){
       const Bt=min(gap(u),sub(B,unit(u)));
       if(Bt[0]<=0n)continue;
       const St=add(Sub,unit(u));
       if(cnt(St,add(St,Bt),false,fd,ps)>0n)rec(St,Bt,i+1,u);
     }
   };
   rec([0n,1n],U,0,n);out.cross[K]+=Number(best);
 }
 if(q<=180n)out.inv+=invPairs(fd,P,U,n,q,ps);
}
const groups=[65n,67n,72n,77n,81n,97n,101n,105n,119n,121n,125n,128n,135n,137n,143n,149n,169n,175n,180n,196n,243n,256n,289n,343n,377n,400n,512n,729n,1024n,2187n];
const BA=[0n,1n,9n,73n];
let exact={miss_first:0,miss_at_first:0,second:0,lag1:0,lag2:0,lag3:0,miss_after_first:0};
for(const q of groups){
 const F=fs(q),Y=ceilrt(q,3n),dims={first:0,cross:BA.map(_=>0),inv:0,missFirst:0,missAt:0}; 
 const first=(W,P,U,old)=>{
   parents++;if(W.length>10)throw Error('test guard');
   if(lt(lo,P)&&lt(P,hi)&&P[1]==q)dims.missFirst++;
   const Nmax=ceilrt(q*P[1],2n);let start=nxt(U);
   if(start<=old)start=old+1n;
   for(let n=start;n<=Nmax;n++){
      const B=min(gap(n),sub(U,unit(n))),R=add(P,unit(n));
      if(B[0]<=0n)continue;
      const hit=R[1]==q;
      const hits=count0(R,add(R,B),q,F);
      if(n<Y){if(hit||hits>0n)first([...W,n],R,B,n);continue;}
      if(hit)dims.missAt++;
      if(hits<=0n)continue;
      const before=dims.first;
      for(const h of divs(fs(g(q,R[1]))))consume(q,[...W,n],R,B,n,F,h,dims,BA);
      A(dims.first-before==Number(hits),'original-coordinate sum cancels correctly');
   }
 };
 first([4n],lo,w0,4n);
 const dir={first:0,cross:BA.map(_=>0),missFirst:0,missAt:0,inv:0};
 for(let a=q/16n+1n;9n*a<q;a++){
   if(g(a,q)!=1n)continue;inputs++;
   const T=trace(a,q),{first:j,second:k,W,D,R:r,old,ds}=T;
   if(j<0){A(r[0]==0n,'no crossing also finite');dir.missFirst++;exact.miss_first++;continue;}
   if(ds[j]==1n&&W.length==j+1){A(r[0]==0n,'first terminal');dir.missAt++;exact.miss_at_first++;continue;}
   dir.first++;const n=W[j];
   A(D<=old[1]*n*n/g(old[1],n*n),'exact pre-first lcm');
   if(k<0){A(r[0]==0n&&W.length-j-1==2,'positive missed branch');dir.inv++;exact.miss_after_first++;continue;}
   exact.second++; const lag=k-j; A(lag<=3,'small grid bound');exact['lag'+lag]++;
   const m=ceilrt(D,3n)>n+1n?ceilrt(D,3n):n+1n;
   for(let l=0;l<BA.length;l++)if(BA[l]==0n||W[k]<m+BA[l])dir.cross[l]++;
 }
 for(const tag of ['first','missFirst','missAt'])A(dir[tag]==dims[tag],tag);
 if(q<=180n)A(dir.inv==dims.inv,'full missed-pair inverse');
 A(dir.cross.every((v,i)=>v==dims.cross[i]),'original numerator counts all bands');
}
for(let m=5n;m<=32n;m++){
 const n=1n<<m,q=n*n,a=q/16n+1n,T=trace(a,q);
 A(g(a,q)==1n&&T.W[0]==4n&&T.W[1]==n&&T.first==1&&T.second==-1&&T.R[0]==0n,'native first-terminal dyadic');
}
const Q=52477963520n;
const head=add(lo,unit(6401n)),fd=fiber(head,Q,1n),RR=[];
consume(Q,[4n,6401n],head,gap(6401n),6401n,fs(Q),1n,{get first(){return RR[0]||0},set first(x){RR[0]=x},cross:[0],inv:0},[0n]);
A(RR[0]==1,'native one-point reaches second crossing');
const T=trace(3279874001n,Q);
A(T.first==1&&T.second==3&&T.R[0]==0n&&T.D==2150169156190219520n,'native second is terminal');
for(let u=5n;u<=100n;u++)for(let v=u+1n;v<=3n*u;v++){
 const r=add(unit(u),unit(v)),G=g(u,v),s=u/G,t=v/G,del=g(s*s+t*t,G*G),Gamma=G*G*del;
 A(r[0]==(s*s+t*t)/del&&r[1]*Gamma==u*u*v*v,'norm exact');
 if(lt(unit(v),gap(u))&&v**3n<r[1]){
  norms++;
  A(v*Gamma<u*u,'strict final comparison');
  for(const [p,e] of fs(r[1]))if(e%2){
    A(exp(u,p)==exp(v,p) && exp(Gamma,p)>=e+2,'genuine two-term odd valuation');
  }
 }
}

const localFixture=trace(7329n,67600n);
A(localFixture.first==-1&&localFixture.R[0]==0n&&localFixture.W.join()==='4,5,13','late pair alone is not a native missed second after first crossing');
A(add(unit(5n),unit(13n))[1]==4225n&&13n**3n<4225n,'local two-term noncrossing example');
return {checks,parents,fibers,inputs,intervals,inverse,norms,groups:groups.length,exact};


})(),null,2));
