
// Exact elementary certificates for the polynomial proper-scale obstruction.
// This does not assert that any of the polynomial recipes give infinitely many prime values.
const mod=(a,n)=>(a%n+n)%n;
const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a<0n?-a:a;};
function inv(a,n){const N=n;let u=1n,v=0n;for(a=mod(a,n);n;){const q=a/n;[a,n]=[n,a-q*n];[u,v]=[v,u-q*v];}if(a!==1n)throw Error("unit");return mod(u,N);}
const abs=a=>a<0n?-a:a;
const cut=a=>{while(a.length&&a.at(-1)===0n)a.pop();return a;};
const add=(a,b)=>cut(Array.from({length:Math.max(a.length,b.length)},(_,i)=>(a[i]||0n)+(b[i]||0n)));
const scale=(a,k)=>cut(a.map(x=>x*k));
function mul(a,b){const c=Array(a.length+b.length-1).fill(0n);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]+=a[i]*b[j];return cut(c);}
function rem(a,b){a=cut(a.slice());if(b.at(-1)!==1n)throw Error("monic");while(a.length>=b.length){const i=a.length-b.length,z=a.at(-1);
 for(let j=0;j<b.length;j++)a[i+j]-=z*b[j];cut(a);}return a;}
function monic(c,k){return [BigInt(c),...Array(k-1).fill(0n),1n];}
const sq=x=>mul(x,x);
const norm=(T,M,P)=>scale(add(add(sq(mul(T,M)),sq(mul(T,P))),sq(mul(M,P))),400n);
const V=(T,M,P)=>mul(mul(T,M),P);
const comp=(a,g)=>{const c=Array((a.length-1)*g+1).fill(0n);a.forEach((x,i)=>c[i*g]=x);return cut(c);};
let checks=0;
function ok(c,n){checks++;if(!c)throw Error(n);}
const R7=[4,2,6,0,5,4,5,3,0,5,5,2,6,0,2,2,5,3,3].map(BigInt);
const rec=JSON.parse("{\"det\":\"125260225332831746946543739897975661463002730287490662400000000000000000000000000000000000000\",\"d\":\"406160963307287884800\",\"n\":[\"-42505039535667342\",\"-52585429658771760\",\"93164473693334100\",\"-85916860039751370\",\"21234376495055817\",\"-21926328744462300\",\"-3248410272993422\",\"-17363176536183845\",\"22419558132414856\",\"-27320547696106880\",\"-10543815262306380\",\"13908409531447380\",\"-11349495404241042\",\"-35856066903615\",\"-2888817123722364\",\"526093381095770\",\"-5876001499607965\",\"7228319955553400\",\"-4994566387270162\"],\"mod7d\":\"6\",\"certificateRemainder\":[]}");
const D=BigInt(rec.d), N=rec.n.map(BigInt);
const pol=[monic(2,4),monic(3,6),monic(5,9)],v=V(...pol),S=norm(...pol);
ok(v.length===20&&S.length===31,"base degrees");
ok(rem(add([1n],mul(S,R7)),v).every(x=>mod(x,7n)===0n),"exact inverse identity over F_7");
ok(R7.length===19&&R7.at(-1)===3n,"top degree survives mod 7");
ok(rem(add([D],mul(S,N)),v).length===0&&D===406160963307287884800n,"exact rational inverse integer certificate");
ok(mod(D,7n)!==0n&&N.every((n,i)=>mod(n*inv(D,7n),7n)===R7[i]),"rational coefficients reduce to claimed inverse");
for(const g of [1,2,3,4,7,8,13]){
 const shp=pol.map(x=>comp(x,g));
 const Vg=V(...shp),Sg=norm(...shp),Rg=comp(R7,g);
 ok(Vg.length-1===19*g && Rg.length-1===18*g&&16*g<18*g&&Rg.at(-1)===3n,"exact composition and scale gap");
 ok(rem(add([1n],mul(Sg,Rg)),Vg).every(x=>mod(x,7n)===0n),"composed exact inverse identity");
}
const L=abs(N.at(-1)),C=N.slice(0,-1).reduce((a,n)=>a+abs(n),0n),Y=4n*L+1n;
ok(N.at(-1)<0n&&C<L*Y&&162n*D<Y**3n,"explicit cutoff controls negative inverse polynomial and lattice step");
ok(Y===19978265549080649n&&8n*517n**3n<9n*512n**3n,"explicit Y and native older B upper bound for y>=2");
const z0=JSON.parse("{\"m\":\"4097000\",\"p0\":\"3737781\",\"values\":[\"196656001\",\"94231001\",\"20177365781\"]}");
const M0=BigInt(z0.m), P0=BigInt(z0.p0), u=z0.values.map(BigInt), a=u.map(x=>x-1n);
function trial(p){if(p<2n)return false;for(let d=2n;d*d<=p;d++)if(p%d===0n)return false;return true;}
ok(u.every(trial)&&u.every(x=>x>38n),"simultaneous prime polynomial values at parameter 1, not a native old word");
ok(M0===4097000n&&u[0]%M0===1n&&u[1]%M0===1n&&u[2]%M0===P0,"recipe respects neutral and charged scaffold progressions");
ok(P0%8n===5n&&(4097n*P0)%125n===7n&&(5n*241n*P0)%17n===1n&&(10n*17n*P0)%241n===1n,"full fixed scaffold class");
ok(a.map(c=>String(c%7n)).join()==="2,3,5","same inverse residue family");
ok(a[0]%17n===0n&&a[1]%17n===0n&&a[0]%(17n**2n)!==0n&&a[1]%(17n**2n)!==0n&&a[2]%11n===0n&&a[2]%(11n**2n)!==0n,"three separate Eisenstein tests");
const good=[monic(a[0],8),monic(a[1],12),monic(a[2],18)], vg=V(...good), sg=norm(...good);
ok(good.every(s=>s[0]>0n&&(s.length-1)%2===0)&&vg.length-1===38,"even-degree nontrivial polynomial example");
ok(rem(add([1n],mul(sg,comp(R7,2))),vg).every(x=>mod(x,7n)===0n),"obstruction for genuinely fixed-unit-compatible family");
for(const r of u){ok(gcd(r,M0)===1n&&r>BigInt(vg.length-1),"possible bad moduli from the value at 1 exceed degree; thus no fixed divisor");}
console.log(JSON.stringify({checks,F7Top:"3X^18",exactDenominator:String(D),exactNegativeLeadingNumerator:String(N.at(-1)),baseCutoff:String(Y),unitClassExampleConstants:a.map(String),scope:"polynomial recipe exclusion only; no native all-norm survivor"}));
