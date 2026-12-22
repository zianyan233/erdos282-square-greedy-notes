
// Standalone arithmetic replay for the pair 22111 chronology.
// The only explicit prime triplet here is a previously known out-of-band arithmetic survivor.
const mod=(a,n)=>(a%n+n)%n;
const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a<0n?-a:a;};
const inv=(a,n)=>{const N=n;let u=1n,v=0n;for(a=mod(a,n);n;){const q=a/n;[a,n]=[n,a-q*n];[u,v]=[v,u-q*v];}if(a!==1n)throw Error("not unit");return mod(u,N);};
const pow=(a,b,n)=>{let c=1n;for(a=mod(a,n);b;b>>=1n,a=a*a%n)if(b&1n)c=c*a%n;return c;};
function CR(rows){let a=0n,M=1n;for(const [x,l] of rows){a+=M*mod((x-a)*inv(M,l),l);M*=l;}return [a,M];}
function sr(n){if(n<2n)return n;let a=1n<<BigInt(Math.ceil(n.toString(2).length/2));for(;;){const z=(a+n/a)>>1n;if(z>=a)return a;a=z;}}
const f=(a,b=1n)=>{const g=gcd(a,b);return [a/g,b/g];};
const add=([a,b],[c,d])=>f(a*d+b*c,b*d);
const sub=([a,b],[c,d])=>f(a*d-b*c,b*d);
const lt=([a,b],[c,d])=>a*d<b*c;
const U=x=>[1n,x*x];
const gap=x=>sub(U(x-1n),U(x));
function nxt([a,b]){const u=sr(b/a);return a*u*u===b?u:u+1n;}
function smallPrime(p){if(p<2n)return false;for(let a=2n;a*a<=p;a++)if(p%a===0n)return false;return true;}
let checks=0;
function ok(x,m){checks++;if(!x)throw Error(m);}

const E=17n*241n,pResidue=CR([[inv(5n*241n,17n),17n],[inv(10n*17n,241n),241n]])[0];
const zResidue=mod(-2n*inv(400n*pResidue,E),E);
ok(E===4097n&&zResidue===3578n&&E-zResidue===519n,"exact signed native threshold residues");
for(const [l,v] of [[17n,8n],[241n,204n]]){
 ok(zResidue%l===v&&mod(400n*pResidue*v+2n,l)===0n,"literal earlier two-core residue");
}
ok(486n*2n**13n<3n*3n**13n,"6/e_d<1/27 at d=13");
ok(3n*2n**3n*9n===8n*3n**3n,"older complete higher block scale 8/9−3/e_d");
ok(1n+3n<12n && 4n+6n+9n===19n,"carry O(p^(4/27)) below t scale p^(4/9), V scale p^(19/9)");
ok(3n*19n>6n*9n,"triplet inverse unique in all sufficiently large native windows");

const t=10601n,m=1091521n,p=1140376213n,V=t*m*p,S2=t*t*m*m+t*t*p*p+m*m*p*p;
ok([t,m,p].every(smallPrime),"literal triplet exact primes");
ok([[482n,t],[t,m],[m,p]].every(([x,y])=>y*y>=x**3n&&10000n*y*y<=10201n*x**3n),"triplet in consecutive real 1% bands");
const beta=mod(-inv(400n*S2,V),V);
const L=p**3n/V+1n,U0=(8n*p**3n-1n)/V;
ok(beta===7168745858261430922n && (1n+400n*S2*beta)%V===0n,"exact inverse of three source first norms");
ok(V**3n>64n*p**6n&&U0*U0<V,"native squared source cofactor is below CRT period");
ok(L===112387335n&&U0===899098672n&&beta>U0*U0,"whole literal native window excluded for this triple");

const C=119673221541929178918310681484815558598891574527877n,r=C*2n**171n+1n;
ok(C%2n===1n&&C<2n**171n&&pow(5n,(r-1n)/2n,r)===r-1n,"exact old arithmetic Proth certificate");
const B=E*r,q=B*V,N=20n*q;
ok(q>8n*p**3n&&r>8n*p**3n&&B*B>V&&B*B%V===beta,"same all-first moving residue exists genuinely but only out of band");
const word=[4n,20n,68n,482n,t,m,p,r],literal=word.slice(0,-1);
const H=1n+word.reduce((a,w)=>{ok(N%w===0n,"exact proposed old source allocation");return a+(N/w)**2n;},0n);
ok(H%400n===0n&&word.reduce((a,w)=>a*w,1n)===640n*q,"old support arithmetic");
const primes=[17n,241n,t,m,p],rows=[];
for(const l of primes){ok(H%l===0n&&H%(l*l)!==0n,"proposed valuation-one row");rows.push([mod((H/l)*inv(400n*q/l,l),l),l]);}
rows.push([mod((H/400n)*inv(q,5n),5n),5n],[mod((H/400n)*inv(q,16n),16n),16n]);
const [a0,P0]=CR(rows);
let S=f(0n),cap=f(1n);
for(const w of literal){S=add(S,U(w));cap=sub(cap,U(w));cap=lt(cap,gap(w))?cap:gap(w);ok(cap[0]>0n,"exact prior corridor cap");}
const firsta=q*S[0]/S[1]+1n,a=firsta+mod(a0-firsta,P0);
ok(gcd(a,q)===1n&&lt(S,[a,q])&&lt([a,q],add(S,cap)),"actual reduced original point in old corridor");
let R=f(a,q);
for(const w of literal){ok(nxt(R)===w,"exact original genuine old roots through p in out-of-band fixture");R=sub(R,U(w));}
const D=400n*q*a-H;
ok(primes.every(l=>D%(l*l)===0n)&&D%125n===0n&&D%256n===0n,"actual all-three moving higher comparison for wrong-scale fixture");
const F=H/(400n*V), z=B*a-F;
ok(H%(400n*V)===0n&&D===400n*V*z,"exact normalized carry identity in out-of-band comparison");
ok(nxt(R)!==N&&H%r!==0n&&r**3n>q,"missing formal earlier source cannot be admitted");

// Exact endpoint conventions, on an algebraic rational model only.
const pp=1009n,G=997n*pp*pp,nn=40001n;
const star=add(U(pp),U(nn));
const low=f(-G,nn*nn),high=add(low,[G*gap(pp)[0],gap(pp)[1]]);
for(let zz=-4n;zz<=8n;zz++){
 const value=add(star,[zz,G]);
 ok((value[0]>0n&&nxt(value)===pp)===(!lt([zz,1n],low)&&lt([zz,1n],high)),"exact next literal cell, closed lower and open upper");
}
console.log(JSON.stringify({checks,V:String(V),inverseB2:String(beta),nativeB:[String(L),String(U0)],signedCarry:[String(zResidue),String(zResidue-E)],control:"out-of-band true t,m,p and their higher digits; no native all-first triplet claimed"}));
