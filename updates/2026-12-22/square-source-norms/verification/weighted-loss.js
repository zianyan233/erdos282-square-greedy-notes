
// Independent finite replay of weighted lift losses. No primality or analytic distribution claim is delegated to this file.
let checks=0;
const ok=(x,m)=>{checks++;if(!x)throw Error(m);};
const ws=[16n,24n,36n,54n,81n], all=[];
for(let i=0;i<243;i++){let u=i;const row=[];for(let j=0;j<5;j++){row.push(u%3);u=Math.floor(u/3);}
 all.push({row,txt:row.join(""),loss:row.reduce((a,b,j)=>a+(2n-BigInt(b))*ws[j],0n),match:row.filter(w=>w===2).length});}
function record(level,cond,expect,exact){
 const P=all.filter(x=>x.loss>=level&&cond(x.row));
 const mx=P.length?Math.max(...P.map(x=>x.match)):-1;
 const extrema=P.filter(x=>x.match===mx).map(x=>x.txt).sort();
 ok(mx===expect,"maximum check");
 if(exact)ok(extrema.join(",")===exact.slice().sort().join(","),"extremal role check");
 return {mx,extrema};
}
const none=()=>true,p1=a=>a[4]>=1,p2=a=>a[4]===2,mp1=a=>a[3]>=1&&a[4]>=1,all1=a=>a.every(x=>x>=1);
const table={
 m:[record(160n,none,4,["22220"]),record(160n,p1,3,["22201","22002"]),record(160n,p2,3,["22002"]),record(160n,mp1,2),record(160n,all1,2,["22111"])],
 p:[record(241n,none,3,["22200"]),record(241n,p1,2,["22001"]),record(241n,p2,1,["00002","10002"]),record(241n,mp1,1,["20011"]),record(241n,all1,-1,[])]
};
for(const lev of [160n,241n])for(let mask=0;mask<32;mask++){
 const cap=ws.map((w,j)=>w*BigInt((mask>>j)&1?1:2)).sort((a,b)=>a>b?-1:a<b?1:0);
 let j=0,T=0n;while(j<5&&T<lev)T+=cap[j++];
 const predicted=T<lev?-1:5-j;
 const obs=all.filter(o=>o.loss>=lev&&o.row.every((v,k)=>!((mask>>k)&1)||v>=1));
 ok((obs.length?Math.max(...obs.map(o=>o.match)):-1)===predicted,"sorted deficit bound agrees with full finite model");
}
const lo=486n*2n**13n,hi=3n*3n**13n;
ok(lo<hi&&486n*2n**12n>=3n*3n**12n,"uniform loss threshold attained from d=13");
ok(3n**5n*32n===3n*2n**5n*81n,"k older weights use at most 32/81 of p exponent");
for(let k=1n;k<=94n;k++){
 const d=k+5n;
 const EP=3n**d, den=2n**d;
 let S=0n;for(let j=1n;j<=k;j++)S+=3n**j*2n**(d-j);
 ok(S===3n*(3n**k*2n**(d-k)-den)&&81n*S<32n*EP&&2n*S<EP,"geometric BV anchor sum");
}
ok(2n*(4n*729n+256n)<6561n,"t and eighth-back unit moduli below half");
ok(2n*(4n*243n+128n)>2187n,"t and seventh-back larger than half");
ok(49n**2n*101n**3n<50n**2n*100n**3n,"fixed relative bands are near-3/2");
ok(400n<8n*99n&&3n*10000n>10201n,"uniform q/p^3 bracket");
ok(3n*3n**2n>6n*2n**2n,"full p all-moving-first forbidden if two genuinely calibrated earlier");
const raw=[4n,20n,68n,482n,10601n,1091521n,1135752769n,38275919373401n,238204876118706634069n];
const q=490913501784734706111091726956667313384866073339828140757n,a=32017661454936010001731942520304514923144221729730753649n;
const n=20n*q,H=1n+raw.reduce((z,w)=>z+(n/w)**2n,0n),D=400n*q*a-H;
ok(raw.every(w=>n%w===0n)&&H%400n===0n&&D%17n!==0n&&D%241n!==0n,"previous actual finite control has the correctly normalized, nonzero old-source defect");
const pins=raw.slice(-5),base=q/pins.reduce((a0,b)=>a0*b,1n);
function val(t,l){if(t%(l*l)===0n)return 2;if(t%l===0n)return 1;return 0;}
const wanted=pins.map(l=>val(D,l));
ok(wanted[0]===2&&wanted[1]===2&&wanted[3]===0&&wanted[4]===0,"previous actual early simultaneous highs, not last pair");
const Q0=base*base*pins.reduce((mm,l,j)=>mm*l**BigInt(2-wanted[j]),1n);
ok((D*Q0)%(400n*q*q)===0n,"exact integer-lattice normalization on genuine prior control");
// A finite test of literal common-prefix edges, not a new full p trajectory.
const gcd=(u,v)=>{while(v)[u,v]=[v,u%v];return u<0n?-u:u;};
let R=[a,q];const pre=raw.slice(0,-1);
for(const w of pre){const [u,v]=R;ok(u*w*w>=v&&u*(w-1n)**2n<v,"exact observed prefix through m");const y=u*w*w-v,z=v*w*w,G=gcd(y,z);R=[y/G,z/G];}
const asmall=D>0n?D:-D, m=pre.at(-1);
ok(asmall*m*m*(m-1n)**2n<400n*q*q*(2n*m-1n),"actual case within exact m-prefix cap (not the large-family exponent theorem)");
console.log(JSON.stringify({checks,table,finiteControlActualDigitWeights:wanted,scope:"analytic simultaneous-older existence uses BV; no finite large full-p admission asserted"}));
