
// Standalone integer replay for the two earlier old higher digits.
// The analytic large-band existence uses classical Bombieri--Vinogradov; this file checks finite algebra and one genuine original stub.
const fixture=JSON.parse("{\"data\":{\"h\":\"482\",\"r\":\"10601\",\"s\":\"1091521\",\"t\":\"1135752769\",\"m\":\"38275919373401\",\"p\":\"238204876118706634069\",\"y\":\"30780507931946069\",\"J\":\"47407264253737000\",\"ir\":\"10076\",\"is\":\"371918\"},\"cert\":[[\"1091521\",[[\"2\",6,\"11\"],[\"3\",2,\"3\"],[\"5\",1,\"2\"],[\"379\",1,\"2\"]]],[\"1135752769\",[[\"2\",6,\"11\"],[\"3\",2,\"5\"],[\"443\",1,\"2\"],[\"4451\",1,\"2\"]]],[\"2462329\",[[\"2\",3,\"29\"],[\"3\",2,\"2\"],[\"11\",1,\"2\"],[\"3109\",1,\"2\"]]],[\"38275919373401\",[[\"2\",3,\"3\"],[\"5\",2,\"2\"],[\"77723\",1,\"2\"],[\"2462329\",1,\"2\"]]],[\"238204876118706634069\",[[\"2\",2,\"2\"],[\"3\",2,\"2\"],[\"1489\",1,\"2\"],[\"1873\",1,\"2\"],[\"2437\",1,\"2\"],[\"23833\",1,\"2\"],[\"40849\",1,\"2\"]]]],\"bands\":[[\"1135752638\",\"1147110163\"],[\"38275919373054\",\"38658678566784\"],[\"236803679703826214517\",\"239171716500864476661\"]]}");
const mod=(a,p)=>(a%p+p)%p;
const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a<0n?-a:a;};
const inv=(a,n)=>{const N=n;let u=1n,v=0n;for(a=mod(a,n);n;){const q=a/n;[a,n]=[n,a-q*n];[u,v]=[v,u-q*v]}if(a!==1n)throw Error("not unit");return mod(u,N);};
const pow=(a,b,n)=>{let c=1n;for(a=mod(a,n);b;b>>=1n,a=a*a%n)if(b&1n)c=c*a%n;return c;};
function CR(rows){let a=0n,M=1n;for(const [x,q] of rows){a+=M*mod((x-a)*inv(M,q),q);M*=q;}return [a,M];}
let checks=0;
function ok(x,n){checks++;if(!x)throw Error(n);}
function trial(p){if(p<2n)return false;for(let d=2n;d*d<=p;d++)if(p%d===0n)return false;return true;}
const primeSet=new Set();
for(const [n,fs] of fixture.cert){
 const p=BigInt(n);let F=1n;
 for(const [k,e,a0] of fs){
  const l=BigInt(k),a=BigInt(a0);
  ok(primeSet.has(l)||(l<100000n&&trial(l)),"Pocklington factor prime");
  F*=l**BigInt(e);
  ok(pow(a,p-1n,p)===1n&&gcd(pow(a,(p-1n)/l,p)-1n,p)===1n,"Pocklington witness");
 }
 ok((p-1n)%F===0n&&F*F>p,"Pocklington known factor bound");
 primeSet.add(p);
}
const f=(a,b=1n)=>{const d=gcd(a,b);return [a/d,b/d]};
const add=([a,b],[c,d])=>f(a*d+b*c,b*d);
const sub=([a,b],[c,d])=>f(a*d-b*c,b*d);
const lt=([a,b],[c,d])=>a*d<b*c;
const U=x=>[1n,x*x];
const gap=x=>sub(U(x-1n),U(x));
function sr(n){if(n<2n)return n;let a=1n<<BigInt(Math.ceil(n.toString(2).length/2));while(true){const b=(a+n/a)>>1n;if(b>=a)return a;a=b;}}
const choices=Object.fromEntries(Object.entries(fixture.data).map(([k,v])=>[k,BigInt(v)]));
const {h,r,s,t,m,p,y,J}=choices;
const A=4097n,q=A*r*s*t*m*p,N=20n*q;
ok(primeSet.has(p)&&primeSet.has(t)&&primeSet.has(m)&&primeSet.has(s)&&trial(r)&&trial(17n)&&trial(241n),"full squarefree support primes");
ok(h===482n&&q%125n===7n&&p%8n===5n,"fixed leading residues");
const [r0,M0]=CR([[5n,8n],[mod(7n*inv(A,125n),125n),125n],[inv(5n*241n,17n),17n],[inv(10n*17n,241n),241n]]);
ok(gcd(r0,M0)===1n&&mod(4097n*r0,125n)===7n,"neutral-prefix analytic scaffold uses a unit CRT class");
const ex=[48n,72n,108n,162n,243n], ep=ex[4];
ok(M0===4097000n&&2n*(ex[0]+ex[1])===ep-3n,"exact below-half BV power gap");
ok(96n+ex.reduce((u,v)=>u+v,0n)===3n*ep,"source denominator and p^3 exponents");
ok(3n*100n**2n>101n**2n && 4n*101n**4n<8n*100n**4n,"full threshold band ratios in true asymptotic construction");
ok(8n*86n*25n>51n*243n,"old cap independence constant");
const named=[r,s,t,m,p];
for(let i=0;i<5;i++){
 const u=named[i],e=ex[i];
 ok(u**32n>=h**e&&(100n*u)**32n<=101n**32n*h**e,"exact five chosen root bands");
 if(i<4)ok(u%8n===1n,"early source uncharged");
}
const old=[4n,20n,68n,h,r,s,t,m,p];
ok(old.reduce((a,b)=>a*b,1n)===640n*q&&old.every(x=>N%x===0n),"formal complete old support exact");
let W=f(0n,1n),cap=f(1n);
for(const w of old.slice(0,-1)){W=add(W,U(w));cap=sub(cap,U(w));if(lt(gap(w),cap))cap=gap(w);ok(cap[0]>0n,"all exact old-root prefix caps");}
const H=1n+old.reduce((a,w)=>a+(N/w)**2n,0n);
ok(H%400n===0n&&H%17n===2n&&H%241n===2n,"ordinary clearing and actual earlier first failures");
ok(p%J===y&&J===M0*r*s,"moving final CRT residue");
for(const l of [r,s]){
 ok(H%l===0n&&H%(l*l)!==0n,"both calibrated old firsts exact valuation one");
 ok(mod(H,l*l)===mod(1n+(N/l)**2n,l*l),"one literal old source contribution at ell");
 // Exactly one exceptional second digit in the chosen first class, without any primality assumption on lifts.
 const v=20n*(q/p)/l;
 const v0=1n+(v*p)**2n;
 const excluded=mod(-(v0/l)*inv(2n*v*v*p*J/l,l),l);
 for(const k of [0n,excluded,excluded+1n,l-1n]){
  const pp=p+k*J;
  ok(((1n+(v*pp)**2n)%(l*l)===0n)===(mod(k,l)===excluded),"unique exceptional higher lift");
 }
}
const formal=[H,N*N];
let RR=formal;
for(const w of old.concat(N)){
 ok(RR[0]*w*w>=RR[1]&&RR[0]*(w-1n)**2n<RR[1],"all literal formal reverse inequalities");
 RR=sub(RR,U(w));
}
ok(RR[0]===0n&&gcd(H,N*N)>0n&&N*N/gcd(H,N*N)!==q,"formal reverse sum has wrong denominator");
const dig=(l)=>mod((H/l)*inv(400n*(q/l),l),l);
const [a0,P]=CR([[dig(r),r],[dig(s),s],[mod((H/400n)*inv(q,2048n),2048n),2048n],[mod((H/400n)*inv(q,5n),5n),5n]]);
const Mid=add(W,f(cap[0],2n*cap[1]));
let a=q*Mid[0]/Mid[1];a+=mod(a0-a,P);
while(gcd(a,q)!==1n)a+=P;
let R=f(a,q),trace=[],i0=-1,i1=-1,Aft=0n,pos=false;
for(let k=0;k<40&&R[0];k++){
 const x0=sr(R[1]/R[0]),x=R[0]*x0*x0===R[1]?x0:x0+1n;
 ok(R[0]*x*x>=R[1]&&R[0]*(x-1n)**2n<R[1],"literal original forward inequalities");
 R=sub(R,U(x));trace.push(x);
 if(i0<0&&x**3n>=q){i0=k;Aft=R[1];pos=R[0]>0n;}
 else if(i0>=0&&x**3n>=Aft){i1=k;break;}
}
ok(trace.slice(0,old.length-1).join()===old.slice(0,-1).join()&&gcd(a,q)===1n,"genuine original prefix through m");
const D=400n*q*a-H;
ok(D%(400n*r*r*s*s)===0n&&D%17n!==0n&&D!==0n,"actual two old higher checks and independent nonzero defect");
ok(i0>=0&&i1>i0&&pos,"positive first and second control crossings");
ok(p**3n>q&&trace[old.length-1]!==p,"finite literal prefix only; not in analytic threshold range");
// The three exact terminal-age exponent signatures, in units of 1/32 of log_h.
const weights=[];
for(let T=0n;T<=2n;T++)for(let M=0n;M<=2n;M++)for(let P0=0n;P0<=2n;P0++){
 const E=192n+(2n-T)*108n+(2n-M)*162n+(2n-P0)*243n;
 const good=E<486n;
 const expect=P0===2n&&(M===2n||(T>=1n&&M>=1n)) || P0===1n&&T===2n&&M===2n;
 ok(good===expect,"exact three minimal signatures at prefix through m");
 if(good)weights.push([Number(T),Number(M),Number(P0)]);
}
ok(192n<3n*72n&&ep-ex[0]-ex[1]===123n,"prefix through s all-three-higher scale and room for numerator CRT");
ok(486n-(192n+2n*108n)===78n&&486n-(192n+108n+162n)===24n&&486n-(192n+243n)===51n,"strict signature gaps");
console.log(JSON.stringify({checks,q:String(q),a:String(a),actual:trace.map(String),first:i0,second:i1,fixedP:String(P),rDigit:String(dig(r)),sDigit:String(dig(s)),mFirst:H%m===0n,pFirst:H%p===0n,weights,scaleBoundary:"finite q control p^3>q; analytic existence is separate"}));
