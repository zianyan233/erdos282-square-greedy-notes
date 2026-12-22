// Standalone wrapper for the exact replay body below.
console.log(JSON.stringify((()=>{
"use strict";
// Exact bounded arithmetic and literal greedy replay. Asymptotic claims are in the proof.
let checks=0, arith=0, fibers=0, histories=0, unique=0, deleted=0, partial=0, complete=0, twobad=0, blocked2=0;
function ck(x,m){++checks;if(!x)throw Error(m+" at "+checks);}
const abs=x=>x<0n?-x:x, sq=x=>x*x, mod=(x,p)=>(x%p+p)%p;
function gcd(a,b){a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a;}
function rt(a,b=1n){const g=gcd(a,b);return b<0n?[-a/g,-b/g]:[a/g,b/g];}
const add=([a,b],[c,d])=>rt(a*d+b*c,b*d), sub=([a,b],[c,d])=>rt(a*d-b*c,b*d);
const mul=([a,b],[c,d])=>rt(a*c,b*d), div=([a,b],[c,d])=>rt(a*d,b*c), lt=([a,b],[c,d])=>a*d<c*b, eq=(a,b)=>!lt(a,b)&&!lt(b,a), min=(a,b)=>lt(a,b)?a:b;
const F=rt(1n,16n),G=rt(1n,9n),Z=rt(0n), one=rt(1n), t=n=>rt(1n,sq(n)),gap=n=>sub(t(n-1n),t(n));
function isq(n){if(n<2n)return n;let x=1n<<BigInt((n.toString(2).length+1)>>1);for(;;){const y=(x+n/x)>>1n;if(y>=x)return x;x=y;}}
function root([a,b]){const n=isq(b/a);return n*n*a===b?n:n+1n;}
function take(r,k){
 const w=[];let S=Z;
 for(let i=0;i<k&&r[0];i++){const n=root(r);ck(!w.length||n>w.at(-1),"actual strictly increasing root");ck(!lt(r,t(n))&&lt(r,t(n-1n)),"exact square ceiling");
 w.push(n);r=sub(r,t(n));S=add(S,t(n));}
 return {w,S,r};
}
function cap(w){let U=null,p=Z;for(let j=w.length-1;j>=0;j--){const d=sub(gap(w[j]),p);U=U===null?d:min(U,d);p=add(p,t(w[j]));}return U;}
function inv(a,p){if(p===1n)return 0n;let [r,s,x,y]=[mod(a,p),p,1n,0n];while(s){let z=r/s;[r,s,x,y]=[s,r-z*s,y,x-z*y];}ck(r===1n,"inverse at unit");return mod(x,p);}
function primes(n){const r=[];for(let p=2n;p*p<=n;p+=p===2n?1n:2n)if(n%p===0n){r.push(p);while(n%p===0n)n/=p;}if(n>1n)r.push(n);return r;}
function nu(n,p){let e=0;while(n%p===0n){n/=p;++e;}return e;}
function mob(ps){let w=[[1n,1n]];for(const p of ps)w.push(...w.map(([a,b])=>[a*p,-b]));return w;}
function ceil([a,b]){return (a+b-1n)/b;}
function fresh(d,U,ps){const T=mul(rt(d),U);return mob(ps).reduce((x,[p,sg])=>x+sg*(ceil(mul(T,rt(1n,p)))-1n),0n);}
function routing(a,q,A,B){
 const H=gcd(q,B),Q=q/H,M=B/H,W=a*M-A*Q,g=gcd(W,H);
 if(!W)return null;
 const d=q*M/g,b=W/g,r=sub(rt(a,q),rt(A,B));
 ck(gcd(g,Q*M)===1n&&r[0]===b&&r[1]===d,"full reduced carry, not just congruence");
 ck(mod(g*b+A*Q,M)===0n,"literal progression");
 return {g,b,d,M,Q,H};
}
for(let q=5n;q<=100n;q++){
 for(const B of [3n,4n,8n,9n,12n,15n,16n,18n,24n,25n,36n,49n,64n]){
  const A=1n,H=gcd(q,B),Q=q/H,M=B/H;
  const all=new Map();
  for(let a=1n;a<q;a++)if(gcd(a,q)===1n&&a*B>A*q){
   const R=routing(a,q,A,B);++arith;if(!all.has(R.g))all.set(R.g,[]);all.get(R.g).push(a);
  }
  for(let g=1n;g<=H;g++){
   if(H%g||gcd(g,Q*M)>1n)continue;
   const aa=mod(A*Q*inv(M,g),g),bb=(aa*M-A*Q)/g,d=q*M/g;
   let rho=one,D=1n;
   const bad={};
   for(const p of primes(q)){
    const e=nu(q,p),f=nu(B,p),c=nu(g,p), L=e!==f?1:c===0?2:c<e?1:0;
    if(c>0&&c<e)++partial;if(c>0&&c===e)++complete;if(L===2)++twobad;if(p===2n&&L===2)++blocked2;
    const rr=new Set();
    for(let k=0n;k<p;k++)if((aa+g*k)%p===0n||(d%p===0n&&(bb+M*k)%p===0n))rr.add(String(k));
    ck(rr.size===L,"exact local forbidden-class table incl 2 and cancellations");
    rho=mul(rho,rt(p-BigInt(L),p));D*=1n+BigInt(L);bad[p]=rr;
   }
   const direct=[];for(let k=0n;aa+g*k<q;++k){
    const a=aa+g*k,b=bb+M*k;
    if(a<=0n||b<=0n)continue;
    const admissible=primes(q).every(p=>!bad[p].has(String(k%p)));
    ck(admissible===(gcd(a,q)===1n&&gcd(b,d)===1n),"CRT dictated eligibility equals both gcds");
    if(admissible) direct.push(a);
   }
   ck(direct.join()===(all.get(g)??[]).join(),"complete translated fiber equals direct rational subtraction");
   const E=mul(mul(rt(q,g),rho),rt(B-A,B));
   ck(!lt(rt(2n*D),rt(abs(BigInt(direct.length)*E[1]-E[0]),E[1])),"interval discrepancy with all cancellations");
   ++fibers;
  }
 }
}
for(const q of [101n,151n,251n,256n,420n,512n,720n]){
 for(let a=q/16n;a<=q/9n+1n;a++)if(gcd(a,q)===1n){
  const x=rt(a,q);if(!lt(F,x)||!lt(x,G))continue;
  for(let k=1;k<=4;k++){
   const {w,S,r}=take(x,k);if(!r[0]){++deleted;break;}
   ++histories;const U=cap(w),[A,B]=S,[b,d]=r,n=w.at(-1);
   ck(lt(Z,r)&&lt(r,U)&&lt(mul(r,rt((n-1n)**3n)),rt(2n)),"greedy cylinder and finite prediction cutoff");
   const stop=take(S,k);
   ck(!stop.r[0]&&stop.w.join()===w.join(),"actual left endpoint terminates at exact same prefix");
   routing(a,q,A,B);
   if(gcd(B,q)===1n){
    ck(d===q*B&&mod(-b*inv(q,B),B)===A&&(b+q*A)/B===a,"unique exact partial-sum predecessor on coprime slice");
    ++unique;
   }
  }
 }
}
const family=[];
for(const j of [1n,2n,3n,5n,8n,11n,25n,64n,127n,255n]){
 const u=40n*j,n=4n*u*u+1n,v=u*(4n*u*u+3n),N=u*u+1n,Q=4n*v*v/5n,d=Q*n*n,b=(n*n+4n)/5n;
 const x=add(F,add(rt(N,v*v),rt(1n,4n*v*v)));
 ck(sq(n)*N===sq(v)+1n&&x[1]===Q&&lt(F,x)&&lt(x,G),"polynomial native input and exact factor-five reduction");
 const word=[4n,n,2n*v,n*v],a=take(x,4),cut=take(x,2),U=cap(cut.w);
 ck(a.w.join()===word.join()&&!a.r[0],"genuine literal four-term termination");
 ck(cut.r[0]===b&&cut.r[1]===d&&eq(U,gap(n)),"exact crossing remainder and full prefix shell");
 const R=routing(x[0],Q,cut.S[0],cut.S[1]);
 ck(R.g===1n&&R.M===n*n&&R.H===16n&&R.d===d,"literal residual reduction once conditioned");
 ck(4n**3n<Q&&Q<n**3n&&(2n*v)**3n<d&&d<(n*v)**3n,"two thresholds, second crossed exactly at terminal root");
 ck(lt(rt(1n,3n),div(cut.r,U))&&lt(div(cut.r,U),rt(2n,3n)),"true interior, not close to zero window");
 ck(lt(mul(rt(Q),U),one)&&lt(cut.r,U),"true q-slice has exactly one input with this prefix");
 const ps=[...new Set([2n,...primes(v),...primes(n)].map(String))].map(BigInt);
 ck(ps.every(p=>d%p===0n),"fresh residual radical sources");
 const K=fresh(d,U,ps);ck(K>10n&&gcd(b,d)===1n,"unconditioned grid has many points and includes the sole reached state");
 family.push({u:String(u),q:String(Q),n:String(n),v:String(v),d:String(d),b:String(b),fresh:String(K),xNumerator:String(x[0])});
}
return {checks,arith,fibers,histories,unique,deleted,partial,complete,twobad,blocked2,family};

})(),null,2));
