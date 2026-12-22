// Standalone wrapper for the exact replay body below.
console.log(JSON.stringify((()=>{
"use strict";
// Exact bounded replay for the fixed-denominator cylinder proof.
let checks=0, tiny=0, retained=0, parents=0, nGrid=0;
function ck(v,m){++checks;if(!v)throw Error(m+" @"+checks);}
const abs=x=>x<0n?-x:x, sq=x=>x*x, md=(x,p)=>(x%p+p)%p;
function gcd(a,b){a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a;}
function q(a,b=1n){const g=gcd(a,b);return[a/g,b/g];}
const add=([a,b],[c,d])=>q(a*d+b*c,b*d), sub=([a,b],[c,d])=>q(a*d-b*c,b*d);
const mul=([a,b],[c,d])=>q(a*c,b*d), div=([a,b],[c,d])=>q(a*d,b*c);
const lt=([a,b],[c,d])=>a*d<b*c, eq=(a,b)=>!lt(a,b)&&!lt(b,a), min=(a,b)=>lt(a,b)?a:b;
const zero=q(0n),one=q(1n),term=n=>q(1n,sq(n));
const gap=n=>sub(term(n-1n),term(n));
function isq(n){if(n<2n)return n;let r=1n<<BigInt((n.toString(2).length+1)>>1);for(;;){const x=(r+n/r)>>1n;if(x>=r)return r;r=x;}}
const down=([a,b])=>isq(a/b);
function up(x){const r=down(x);return sq(r)*x[1]===x[0]?r:r+1n;}
function literal(r,t){
 const w=[];
 for(let i=0;i<t&&lt(zero,r);i++){const a=up(div(one,r));ck(!w.length||w.at(-1)<a,"direct unused condition");ck(!lt(r,term(a))&&lt(r,term(a-1n)),"direct actual square cut");w.push(a);r=sub(r,term(a));}
 return {w,r};
}
const I={P:term(4n),U:gap(4n),w:[4n]}, eta=q(1n,2n);
function children(C,j){
 ++parents;const {P,U,w}=C,prev=w.at(-1),M=up(div(q(16n*sq(j)),mul(eta,U))), m=down(div(one,U))+1n,theta=div(eta,q(16n*sq(j)));
 ck(prev<m&&m<=M&&lt(term(m),U)&&!lt(term(m-1n),U),"proper first affordable strict root");
 let mass=zero, lostTop=zero;
 const out=[];
 for(let n=m;n<=M;n++){
  const p=add(P,term(n)),u=min(gap(n),sub(U,term(n))),partial=lt(u,gap(n));
  ck(lt(zero,u)&&!lt(add(P,U),add(p,u))&&(!partial||n===m),"child subset; only first partial");
  if(lt(u,mul(theta,gap(n)))){ck(n===m&&partial,"only tiny top removed");++tiny;lostTop=u;continue;}
  if(partial)++retained;mass=add(mass,u);out.push({P:p,U:u,w:[...w,n]});
 }
 const loss=add(lostTop,term(M));
 ck(eq(add(loss,mass),U)&&!lt(mul(U,div(eta,q(4n*sq(j)))),loss),"telescoped mass and summable loss");
 return out;
}
let rows=[I], counts=[1], mass;
for(let j=1n;j<=2n;j++){
 rows=rows.flatMap(C=>children(C,j)).sort((a,b)=>lt(a.P,b.P)?-1:lt(b.P,a.P)?1:0);counts.push(rows.length);
 for(let i=1;i<rows.length;i++)ck(!lt(rows[i].P,add(rows[i-1].P,rows[i-1].U)),"ordered disjoint exact child cells");
 mass=rows.reduce((a,C)=>add(a,C.U),zero);
 ck(!lt(mass,mul(I.U,sub(one,div(eta,q(2n))))),"two-level retention independently summed");
}
for(const C of rows){const A=literal(add(C.P,div(C.U,q(2n))),3);ck(A.w.join()===C.w.join()&&lt(zero,A.r),"independent actual midpoint greed");}
const stress={P:I.P,U:add(term(101n),div(gap(101n),q(10000n))),w:[4n]};
ck(children(stress,1n)[0].w.at(-1)===102n&&tiny>0&&retained>0,"deliberate genuine tiny partial top; both branches exercised");
function primes(q){let r=[];for(let p=2n;p*p<=q;p+=p===2n?1n:2n){
 if(q%p)continue;r.push(p);while(q%p===0n)q/=p;
}if(q>1n)r.push(q);return r;}
function mobs(q){let r=[[1n,1n]];for(const p of primes(q))r.push(...r.map(([d,sg])=>[d*p,-sg]));return r;}
function grid(q0,C){
 const l=mul(q(q0),C.P),h=mul(q(q0),add(C.P,C.U));return[l[0]/l[1]+1n,(h[0]+h[1]-1n)/h[1]-1n];
}
function number(q0,C,ds){return ds.reduce((a,[d,s])=>{const[l,h]=grid(q0/d,C);return a+s*(h-l+1n);},0n);}
const grids=[];
for(const Q of [101n,256n,420n,1009n,4096n,8191n,16384n,65537n]){
 const ds=mobs(Q),phi=ds.reduce((a,[d,s])=>a+s*Q/d,0n), N=number(Q,I,ds), H=rows.reduce((a,C)=>a+number(Q,C,ds),0n);
 let n=0, hit=0, survive=0;
 const [lo,hi]=grid(Q,I);
 for(let z=lo;z<=hi;z++){
  if(gcd(z,Q)!==1n)continue;
  ++n;++nGrid;const x=q(z,Q),g=literal(x,3);if(g.w.length===3&&lt(zero,g.r))survive++;
  let l=0,h=rows.length;while(l<h){const m=(l+h)>>1;if(lt(rows[m].P,x))l=m+1;else h=m;}
  const C=rows[l-1];if(C&&lt(x,add(C.P,C.U))){hit++;ck(g.w.join()===C.w.join()&&lt(zero,g.r),"retained coprime sample uses actual word");}
 }
 const error=2n*BigInt(rows.length)*BigInt(ds.length);
 ck(BigInt(n)===N&&BigInt(hit)===H&&!lt(q(H),sub(mul(q(phi),mass),q(error))),"Möbius count vs exact direct grid");
 grids.push({q:String(Q),n,hit,survive});
}
const D=16384n, p=8191n, C=rows.find(C=>C.w.join()==="4,6,11");
ck(!!C&&primes(p).join()===String(p)&&p%4n===3n,"genuine small cell and old inert prime");
const [lo,hi]=grid(D,C),a=lo+md(7n-lo,8n);ck(a<=hi,"dyadic residue class actually present");
const Y=literal(q(a,D),3),nd=mul(q(D),Y.r);
ck(Y.w.join()===C.w.join()&&nd[1]%2n===1n&&md(nd[0]*nd[1],8n)===7n,"actual dyadic residue 7 survives");
const [b,bHi]=grid(p,C);ck(b<=bHi,"prime grid actually meets same cell");
const G=literal(q(b,p),3);
ck(G.w.join()===C.w.join()&&G.r[0]%p!==0n&&G.r[1]%p===0n&&G.r[1]%sq(p)!==0n,"literal odd inert debt survives through three actual roots");
return {checks,tiny,retained,parents,counts,nGrid,grids,dyadic:{x:[String(a),String(D)],w:Y.w.map(String),r:Y.r.map(String)},prime:{x:[String(b),String(p)],w:G.w.map(String),r:G.r.map(String)}};

})(),null,2));
