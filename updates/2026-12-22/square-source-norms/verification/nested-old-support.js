
// Pure exact replay of inverse residues, fixed-unit admissibility and the first degree-preserving lift.
const fixture=JSON.parse("{\"coeff\":[[\"a\",\"676263708226679001\",\"1967237679538131000\"],[\"z\",\"94679888320017000\",\"178839789048921000\"],[\"v\",\"136759838684469000\",\"178839789048921000\"],[\"w\",\"147279826275582000\",\"178839789048921000\"],[\"b\",\"374189778824720001\",\"2324917257635973000\"],[\"c\",\"1068996733062467781\",\"3397955991929499000\"]],\"param\":[\"51118290930277000\",\"178839789048921000\"]}");
const mod=(x,n)=>(x%n+n)%n;
const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a<0n?-a:a;};
function inv(a,n){const N=n;let u=1n,v=0n;for(a=mod(a,n);n;){const q=a/n;[a,n]=[n,a-q*n];[u,v]=[v,u-q*v];}if(a!==1n)throw Error("unit");return mod(u,N);}
function ring(n){
 const cut=a=>{while(a.length&&a.at(-1)===0n)a.pop();return a;};
 const add=(a,b)=>cut(Array.from({length:Math.max(a.length,b.length)},(_,i)=>mod((a[i]||0n)+(b[i]||0n),n)));
 const scale=(a,k)=>cut(a.map(z=>mod(z*k,n)));
 const mul=(a,b)=>{if(!a.length||!b.length)return[];const c=Array(a.length+b.length-1).fill(0n);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]=mod(c[i+j]+a[i]*b[j],n);return cut(c);};
 function qr(a,b){a=cut(a.map(z=>mod(z,n)));if(b.at(-1)!==1n)throw Error("monic");const q=Array(Math.max(a.length-b.length+1,0)).fill(0n);
  while(a.length>=b.length){const i=a.length-b.length,k=a.at(-1);q[i]=k;for(let j=0;j<b.length;j++)a[i+j]=mod(a[i+j]-k*b[j],n);cut(a);}return [cut(q),a];}
 const val=(a,y)=>a.reduceRight((x,c)=>mod(x*y+c,n),0n);
 return {add,scale,mul,qr,val};
}
const sh=(a,k)=>Array(k).fill(0n).concat(a);
let checks=0;
const ok=(x,m)=>{checks++;if(!x)throw Error(m);};
const eq=(a,b)=>a.length===b.length&&a.every((x,j)=>x===b[j]);

const X7=[2n,0n,0n,0n,1n],R7=[6,0,2,4,1,3,6,4,0,2,0,0,4,1,0,5,3].map(BigInt);
const X17=[12n,11n,14n,2n,1n],R17=[8,8,1,0,9,14,6,7,16,6,8,4,12,13,15,1,6].map(BigInt);
function setup(ell,T,b,c){
 const r=ring(ell),{add,mul,scale}=r;
 T=T.map(x=>mod(x,ell));const M=add(sh(T,2),[mod(b,ell)]),P=add(sh(M,3),[mod(c,ell)]);
 const W=mul(mul(T,M),P),sq=a=>mul(a,a),S=scale(add(add(sq(mul(T,M)),sq(mul(T,P))),sq(mul(M,P))),400n);
 return {...r,T,M,P,W,S};
}
const Z7=setup(7n,X7,3n,5n),Z17=setup(17n,X17,2n,12n);
for(const [r,R,y,square,wanted] of [[Z7,R7,2n,2n,[4n,5n,3n]],[Z17,R17,4n,1n,[1n,1n,8n]]]){
 ok(R.length===17&&R.at(-1)!==0n,"degree 16 inverse residue; degrees 17 and 18 vanish");
 ok(!r.qr(r.add([1n],r.mul(r.S,R)),r.W)[1].length,"exact unit inverse certificate");
 ok(eq([r.T,r.M,r.P].map(x=>r.val(x,y)),wanted)&&r.val(R,y)===square,"literal neutral/charge values and inverse evaluation");
}
ok(3n**2n%7n===2n && 1n**2n%17n===1n,"inverse values really are squares in both residue fields");
let forced=[];
for(let y=0n;y<17n;y++)if(eq([Z17.T,Z17.M,Z17.P].map(x=>Z17.val(x,y)),[1n,1n,8n]))forced.push(y);
ok(eq(forced,[4n])&&Z17.val(R17,4n)!==0n,"actual M0 values force unique Y, then older factor 17 fails");

// Directional differentiation of both upper inverse coefficients, fixing T(Y0).
function partials(ell,r,R,y0){
 const {T,M,P,W,S,add,mul,scale,qr}=r,Q=qr(add([1n],mul(S,R)),W)[0],out=[];
 for(const j of [1,2]){
  const dt=add(sh([1n],j),[-(y0**BigInt(j))]),dM=sh(dt,2),dP=sh(dt,5);
  const dW=add(add(mul(mul(dt,M),P),mul(mul(T,dM),P)),mul(mul(T,M),dP));
  const dPair=(a,b,da,db)=>mul(mul(a,b),add(mul(da,b),mul(a,db)));
  const dS=scale(add(add(dPair(T,M,dt,dM),dPair(T,P,dt,dP)),dPair(M,P,dM,dP)),800n);
  const dR=qr(scale(mul(R,add(mul(Q,dW),scale(mul(dS,R),-1n))),-1n),W)[1];
  out.push([dR[18]||0n,dR[17]||0n]);
 }
 return out;
}
const Jac7=partials(7n,Z7,R7,2n),Jac=partials(17n,Z17,R17,4n);
ok(eq(Jac7[0],[1n,6n])&&eq(Jac7[1],[1n,2n]),"exact invertible degree-constraint Jacobian at 7");
ok(eq(Jac[0],[9n,1n])&&eq(Jac[1],[0n,8n]),"exact invertible degree-constraint Jacobian at 17");
function firstLift(l,R,Jac,y,t0,b,c,w,z0,v0,lead){
 function inverse2(z,v){
  const t=[t0-y**4n-w*y**3n-v*y**2n-z*y,z,v,w,1n],r=setup(l*l,t,b,c);
  const error=r.qr(r.add([1n],r.mul(r.S,R)),r.W)[1];
  ok(error.every(x=>x%l===0n),"unit inverse identity gives exact first Newton lift");
  return r.qr(r.add(R,r.mul(R,error)),r.W)[1];
 }
 const RR=inverse2(z0,v0),u=-(RR[18]||0n)/l,v=-(RR[17]||0n)/l;
 const [[J00,J10],[J01,J11]]=Jac, det=inv(J00*J11-J01*J10,l);
 const alpha=mod(det*(J11*u-J01*v),l),beta=mod(det*(-J10*u+J00*v),l);
 const lift=[z0+l*alpha,v0+l*beta],fin=inverse2(...lift);
 ok(fin.length===17&&mod(fin[16],l)===lead,"degree-16 equality lifted beyond the residue field");
 return lift;
}
const lift7=firstLift(7n,R7,Jac7,2n,4n,-11n,-37n,0n,0n,0n,3n),
      lift=firstLift(17n,R17,Jac,4n,1n,-15n,-56n,2n,11n,14n,6n);

const c=Object.fromEntries(fixture.coeff.map(([k,v])=>[k,BigInt(v)]));
const U=BigInt(fixture.param[0]),D0=BigInt(fixture.param[1]),Y=U*U,M0=4097000n;
const value=c.a+c.z*Y+c.v*Y**2n+c.w*Y**3n+Y**4n,
 mt=Y*Y*value+c.b, pt=Y**3n*mt+c.c;
ok(value%M0===1n&&mt%M0===1n&&pt%M0===3737781n,"exact native unit class on the displayed progression");
ok(U%7n===3n&&U%17n===2n&&D0%M0===0n&&D0%7n===0n,"parameter progression has both evaluation residues");
ok(eq([c.a,c.z,c.v,c.w].map(x=>x%17n),X17.slice(0,4))&&c.b%17n===2n&&c.c%17n===12n,"explicit recipe realizes degree-exception mod17");
ok(eq([c.a,c.z,c.v,c.w,c.b,c.c].map(x=>x%7n),[2n,0n,0n,0n,3n,5n]),"explicit recipe realizes degree-exception mod7");
ok([c.a,c.z,c.v,c.w].every(x=>x%11n===0n)&&c.a%(11n**2n)===11n,"Eisenstein T");
ok([c.a,c.z,c.v,c.w,c.b].every(x=>x%13n===0n)&&c.b%(13n**2n)===13n,"Eisenstein M");
ok(Object.values(c).every(x=>x%19n===0n)&&c.c%(19n**2n)===19n,"Eisenstein P");
const small=[2n,3n,5n,7n,11n,13n,17n,19n,23n,29n,31n,37n,241n];
ok(small.every(l=>D0%l===0n&&gcd(value*mt*pt,l)===1n),"no fixed prime divisor: all relevant finite parameter moduli");
let old=D0;for(const l of small)while(old%l===0n)old/=l;
ok(old===1n,"any remaining prime sees every parameter residue and exceeds the degree 38");
console.log(JSON.stringify({checks,at7:{Y:2,inverse:2,degree:16},at17:{Y:4,inverse:1,degree:16},jacobian:Jac.map(z=>z.map(String)),lift49:lift7.map(String),lift289:lift.map(String),contradiction:"actual older B is divisible by 17; B² = R(Y) is impossible",scope:"coefficient recipe under literal source controls only"}));
