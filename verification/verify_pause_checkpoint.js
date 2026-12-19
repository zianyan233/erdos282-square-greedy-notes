"use strict";
function gcd(a,b) { while (b) [a,b]=[b,a%b]; return a; }
function check(test,msg) { if (!test) throw new Error(msg); }
function isqrt(x) {
  let lo=0n,hi=1n;
  while(hi*hi<=x) hi*=2n;
  while(hi-lo>1n) {
    const m=(lo+hi)/2n;
    if(m*m<=x) lo=m; else hi=m;
  }
  return lo;
}
let count=0;
for(let B=2n;B<=190n;B++) for(let A=1n;A<B;A++) {
  if(gcd(A,B)!==1n) continue;
  let a=A,b=B;
  for(let j=0;j<4;j++) {
    let n=isqrt(b/a);
    if(a*n*n<b) n++;
    if(n<2n) n=2n;
    const s=n*n,h=gcd(b,s),x=b/h,y=s/h,D=a*y-x;
    if(D===0n) break;
    const d=gcd(D,h),full=gcd(a*s-b,b*s);
    check(D>0n && gcd(D,x*y)===1n,"primitive numerator");
    check((a*s-b)/full===D/d && b*s/full===b*y/d,"cancellation");
    check((x+(D/d)*d)%y===0n,"divisibility");
    count++; a=D/d; b=b*y/d;
  }
}
check(count===43612,"unexpected transition count");
console.log(count+" positive square transitions passed");
