(W,N,stride=32,from=0) => {
const w=BigInt(W), edge=150n+w, seed=5n|(0x67ed771fce0944681cc7dbab09da122a6792n<<7n)
let x=seed<<w;const out=[], mask=(1n<<edge)-1n;
for(let tick=0;tick<=from+N*stride;tick++){
 if(tick>=from&&(tick-from)%stride===0)out.push(x)
 x|= ((x>>(w+7n))&3n)<<edge
 x=(x^(x>>1n|x>>2n))&mask
}
return out
}