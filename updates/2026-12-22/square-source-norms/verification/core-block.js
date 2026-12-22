
// Exact standalone arithmetic checks for the square-greedy block transfer.
// Finite trajectories below certify the stub and fixed original residues, not the large support-complete scaffold.
const mod=(a,n)=>(a%n+n)%n;
const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a<0n?-a:a};
const inv=(a,n)=>{const N=n;let u=1n,v=0n;for(a=mod(a,n);n;){const k=a/n;[a,n]=[n,a%n];[u,v]=[v,u-k*v]}if(a!==1n)throw Error("nonunit");return mod(u,N)};
const pow=(a,b,n)=>{let out=1n;for(a=mod(a,n);b;b>>=1n,a=a*a%n)if(b&1n)out=out*a%n;return out};
let checks=0;
function ok(x,label){checks++;if(!x)throw Error(label)}
function CRT(rows){let a=0n,M=1n;for(const [b,n] of rows){a+=M*mod((b-a)*inv(M,n),n);M*=n;}return [a,M]}
const rawCert=JSON.parse("{\"paths\":[[\"1229899863744001\",\"8761851955035181\"],[\"98895456880001\",\"2642358416982181\"]],\"cert\":[[\"1229899863744001\",[[\"2\",9,\"11\"],[\"3\",2,\"2\"],[\"5\",3,\"3\"],[\"19\",1,\"2\"],[\"10601\",2,\"2\"]]],[\"370793\",[[\"2\",3,\"3\"],[\"46349\",1,\"2\"]]],[\"5292699283\",[[\"2\",1,\"2\"],[\"3\",2,\"3\"],[\"13\",1,\"2\"],[\"61\",1,\"2\"],[\"370793\",1,\"2\"]]],[\"8761851955035181\",[[\"2\",2,\"2\"],[\"3\",2,\"2\"],[\"5\",1,\"2\"],[\"17\",1,\"2\"],[\"541\",1,\"2\"],[\"5292699283\",1,\"2\"]]],[\"98895456880001\",[[\"2\",7,\"3\"],[\"5\",4,\"2\"],[\"11\",1,\"2\"],[\"10601\",2,\"2\"]]],[\"14477089727\",[[\"2\",1,\"5\"],[\"11\",1,\"2\"],[\"20963\",1,\"2\"],[\"31391\",1,\"2\"]]],[\"260587615087\",[[\"2\",1,\"3\"],[\"3\",2,\"2\"],[\"14477089727\",1,\"2\"]]],[\"2642358416982181\",[[\"2\",2,\"2\"],[\"3\",1,\"2\"],[\"5\",1,\"2\"],[\"13\",2,\"2\"],[\"260587615087\",1,\"2\"]]]]}");
const done=new Set();
function smallPrime(p){if(p<2n)return false;for(let d=2n;d*d<=p;d++)if(p%d===0n)return false;return true}
for(const [tag,fac] of rawCert.cert){
 const p=BigInt(tag);let F=1n;
 for(const [qt,e,at] of fac){const q=BigInt(qt),a=BigInt(at);ok(done.has(q)||(q<100000n&&smallPrime(q)),"verified Pocklington factor");
  F*=q**BigInt(e);ok(pow(a,p-1n,p)===1n&&gcd(pow(a,(p-1n)/q,p)-1n,p)===1n,"Pocklington witness");}
 ok((p-1n)%F===0n&&F*F>p,"Pocklington known factor above root");done.add(p);
}
const E=17n*241n,L=10240n,r=10601n,j=11n;
const sq=(x,p)=>pow(x,(p-1n)/2n,p)===1n;
for(const l of [17n,41n,73n,97n,113n,137n,193n,241n]){
 ok(smallPrime(l)&&l%8n===1n,"early-prime class");
 const tab=[0n,0n,0n,0n];for(let d=1n;d<l;d++){
  const mask=Number(sq(1n+d,l))+2*Number(sq(1n-d,l));tab[mask]++;
  ok((mask&1)===Number(sq(d+1n,l))&&(mask>>1)===Number(sq(d-1n,l)),"signed conjugation");
 }
 ok(tab[0]===(l-1n)/4n&&tab[1]===(l+3n)/4n&&tab[2]===tab[1]&&tab[3]===(l-9n)/4n,"exact sign counts");
}
ok(E*43n>10n*L && E*43n<20n*L && E*29n>10n*L && gcd(E,L)===1n,"single pair of signs; both fit real wide scale");
ok(35000n>3n*10404n && 35000n<4n*9604n,"stable B/x^3 interval [3,4]");
ok(8n*86n*25n>51n*243n,"all previous large-root caps inactive at current cut");
ok(3n*10000n*E>10201n*L,"both signs fit negative margin");
const ft=(a,b)=>{const g=gcd(a,b);return [a/g,b/g]};
const add=([a,b],[c,d])=>ft(a*d+b*c,b*d);
const sub=([a,b],[c,d])=>ft(a*d-b*c,b*d);
const lt=([a,b],[c,d])=>a*d<c*b;
const U=x=>[1n,x*x];
const dlt=x=>sub(U(x-1n),U(x));
const K=ft(101n**2n*51n*50n**3n,25n**3n*49n**3n);
ok(lt(K,[36n,1n]),"one old higher fit threshold 1296");
ok(99n**2n*35n*25n**3n>101n**2n*51n*10000n,"two old higher fit threshold 35^3");
ok(99n**3n*101n**2n<100n**5n,"predecessor lower multiplier");
const fcap=add(ft(101n**3n,100n**3n),ft(4n*50n**5n,3000n*49n**5n));
ok(lt(fcap,[26n,25n])&&lt([L,E],[72n,25n]),"both signs fit positive margin");
for(const x of [1297n,2003n,10009n,10601n,40009n]){
 const B=101n*x**3n/25n;let y=1n<<BigInt(Math.ceil((x**3n).toString(2).length/2));
 while(true){const g=(y+x**3n/y)>>1n;if(g>=y)break;y=g;}
 if(y*y<x**3n)y++;
 const [a,b]=dlt(y);
 ok(B*B*a<x*x*b,"finite one-literal-successor cell scale arithmetic (not a trajectory)");
}
const base=[4n,20n,68n,482n,r];
let S=ft(0n,1n),cap=ft(1n,1n);
for(const w of base){S=add(S,U(w));cap=sub(cap,U(w));if(lt(dlt(w),cap))cap=dlt(w);ok(cap[0]>0n,"exact stub open ceiling");}
ok(smallPrime(r)&&pow(525n,2n,r)===r-1n,"fixed old target prime and root");
const beta=72458360n;
ok(mod(beta*beta+1n-20n*r*beta,r*r)===0n,"fixed proposed higher at r");
function isqrt(n){if(n<2n)return n;let u=1n<<BigInt(Math.ceil(n.toString(2).length/2));for(;;){const v=(u+n/u)>>1n;if(v>=u)return u;u=v;}}
function next(A,B){const s=isqrt(B/A);return A*s*s===B?s:s+1n}
const rows=[
 {kind:"different required signs", X:[7n,6n], C:[8n,169n], T:[1n,1n], b:309048302750001n,p:13762125592181n,passes:false},
 {kind:"one exact common sign in E projection", X:[7n,8n], C:[8n,187n], T:[6n,182n], b:98895456880001n,p:340229514497181n,passes:true}
];
const reports=[];
for(let i=0;i<rows.length;i++){
 const e=rows[i], [b,p]=rawCert.paths[i].map(BigInt), q=E*r*b*p, C=r*b,V=p;
 const M=1000n*E*r*r;
 ok(done.has(b)&&done.has(p)&&b>r&&p>b,"distinct certified source primes");
 ok(mod(b,M)===e.b&&mod(p,M)===e.p&&b%1000n===1n&&b%(r*r)===1n,"fixed progression lift");
 ok(q%125n===7n&&p%8n===5n&&q%8n===5n,"foreign and dyadic first");
 const old=base.concat(b,p),N=20n*q;
 ok(old.reduce((A,x)=>A*x,1n)===640n*q&&old.every(x=>N%x===0n),"complete assigned source support algebra");
 const H=1n+old.reduce((A,x)=>A+(N/x)**2n,0n);
 ok(H%400n===0n&&H%r===0n&&H%(r*r)!==0n,"own healthy old first and ordinary 2/5");
 const H0=H/400n;
 ok(mod(H0/r*inv(q/r,r),r)===1n,"targeted actual old original residue");
 const digit2=mod(H0*inv(q,2n**j),2n**j),digit5=mod(H0*inv(q,5n),5n);
 const defects=[];
 for(const [k,l,w] of [[0,17n,68n],[1,241n,482n]]){
  const sigma=(w/l)**2n*inv((E/l)**2n*C,l);
  ok(mod(C,l)===e.C[k]&&mod(sigma*L,l)===e.X[k],"literal-root exact X coefficient");
  const z=N/w;
  ok(mod(z,l)===e.T[k]&&mod(H,l)===mod(1n+z*z,l)&&H%l!==0n,"known failed first at original old root");
  for(const D of [L,-L,31n]){
   const u=mod(400n*C*V*V*D+H,l)===0n;
   ok(u===(mod(inv(z*z,l)+1n+sigma*D,l)===0n),"exact carry versus inverse-square equation");
   if(D===L)defects.push(u);
  }
 }
 ok(defects.every(Boolean)===e.passes,"projected common-sign status");
 ok(((400n*C*V*V*L+H)%E===0n)===e.passes,"combined original E equation");
 const [a0,step]=CRT([[1n,r],[digit2,2n**j],[digit5,5n]]);
 const mid=add(S,ft(cap[0],2n*cap[1]));
 const start=q*mid[0]/mid[1];let a=start+mod(a0-start,step);while(gcd(a,q)!==1n)a+=step;
 let A=a,B=q,W=[],first=-1,second=-1,after=0n,positive=false;
 for(let k=0;k<30&&A!==0n;k++){
  const x=next(A,B);ok(A*x*x>=B&&A*(x-1n)**2n<B,"literal original greedy inequalities");
  [A,B]=sub([A,B],U(x));W.push(x);
  if(first<0&&x**3n>=q){first=k;after=B;positive=A>0n;}
  else if(first>=0&&x**3n>=after){second=k;break;}
 }
 ok(W.slice(0,base.length).toString()===base.toString()&&gcd(a,q)===1n,"actual original stub exactly");
 ok(mod(a,2n**j)===digit2&&mod(a,5n)===digit5&&mod(a,r)===1n,"all targeted original fixed digits");
 ok(p**3n>=q&&W[base.length]!==b,"finite stub only: no support admission");
 ok(first>=0&&second>first&&positive,"actual positive first and second crossings");
 reports.push({kind:e.kind,q:String(q),a:String(a),oldStub:W.slice(0,base.length).map(String),first,second,actualNext:String(W[base.length]),fixed:[String(digit2),String(digit5),"1"]});
}
console.log(JSON.stringify({checks,span:"exact block identities, prime certificates and finite native stubs; no large complete admission",reports}));
