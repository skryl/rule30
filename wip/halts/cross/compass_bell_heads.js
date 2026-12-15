(p,mark,w,z=0,width=96,capSteps=70000,limit=30)=>{
  const charge=([i,o],b)=>{let c=(i===mark?[9,23]:[3,25])[+b];return o?26-c:c}
  const slot=i=>[i%p.length,!!(i%2)], step=([i,o])=>[(i+1)%p.length,!o]
  let c=13+26*z, C=2**(Math.floor(Math.log2(c))+1)
  let boot=c;for(let j=w.length-1;j>=0;j--){boot=64*boot-charge(slot(j),w[j])-(j+1<w.length?charge(slot(j+1),w[j+1])+13:0)}
  let arc=((W,N,stride=32,from=0) => {
const w=BigInt(W), edge=150n+w, seed=5n|(0x67ed771fce0944681cc7dbab09da122a6792n<<7n)
let x=seed<<w;const out=[], mask=(1n<<edge)-1n;
for(let tick=0;tick<=from+N*stride;tick++){
 if(tick>=from&&(tick-from)%stride===0)out.push(x)
 x|= ((x>>(w+7n))&3n)<<edge
 x=(x^(x>>1n|x>>2n))&mask
}
return out
})(width,capSteps,32,32*boot+1)
  let budget=100000000,reads=0,left=0,depth=0,diag=0
  const cut=BigInt(width), end=150n+cut, mask=(1n<<end)-1n
  class Pin{
    i=-2
    t=0
    bit(){
      if(this.i< -width||this.t>32*capSteps||--budget<=0)throw new Error(JSON.stringify([this.i,this.t,budget]))
      let row=arc[Math.floor(this.t/32)]
      for(let j=0;j<this.t%32;j++){row|=((row>>(cut+7n))&3n)<<end;row=(row^(row>>1n|row>>2n))&mask}
      reads++
      return Number(row>>BigInt(this.i+width)&1n)
    }
    L(){this.i--;left++;depth=Math.max(depth,-2-this.i)}
    R(){this.i++}
    tick(n=32){this.t+=n;diag+=n}
  }
  const together=(a,b)=>({L(){a.L();b.L()},R(){a.R();b.R()},tick(n){a.tick(n);b.tick(n)},bit:()=>a.bit()})
  const ray=(p,i)=>{for(let j=0;j<i+2;j++)p.R();let v=p.bit();for(let j=0;j<i+2;j++)p.L();return v}
  const hue=p=>{let u=0;for(let i=0;i<5;i++)u+=ray(p,i+7)<<i;return Number((0xa005000100002690047000c0003008bn>>BigInt(u*4))&15n)}
  const scan=(x,y,z=null)=>{
    let pins=z?[x,y,z]:[x,y],wall=z||y,good=true
    while(true){for(let p of pins)p.L();if(wall.bit())break;good=good&&x.bit()===y.bit()}
    let far=x.bit()
    while(true){for(let p of pins)p.R();if(wall.bit())return good?(far?1:2):0}
  }
  function hop(x,y,spent=0){y.tick(32-spent);while(scan(y,x)!==2)y.tick();while(!scan(x,y))x.tick()}
  function pop(x,y,spent=0){let old=hue(x);while(true){hop(x,y,spent);let now=hue(x);if([1,12].includes((now-old+13)%13))return;spent=0;old=now}}
  const vacant=(x,slot)=>hue(x)===(slot[1]?12:1)
  const move=(m,s,e,end,fresh,b)=>{
    while(!scan(s,e))s.tick()
    let a=charge(end,b),rate=64*(63*c-a)-(fresh?0:a+13),period=64*C*63,phase=0
    for(let j=0;j<63;j++){
      do{e.tick();if(phase<rate)m.tick();phase=(phase+1)%period}while(!scan(e,s))
    }
    while(!scan(s,m,e))s.tick()
  }
  const prime=(s,e,t)=>{
    while(!vacant(s,t)){pop(s,e);t=step(t)}
    for(let i=c+1;i<C;i+=i&-i)hop(s,e)
    return t
  }
  const main=new Pin(), spare=new Pin(), aux=new Pin()
  for(let pin of [main,spare,aux])pin.tick()
  let visits=[],endSlot=null,a=slot(0)
  for(let k=0;k<limit;k++){
    let ref=endSlot===null?together(spare,aux):spare
    let empty=vacant(ref,a),wait=a[1]?6:20
    main.tick(wait);let bit=ray(main,15);main.tick(1);let gate=ray(main,9)
    visits.push([main.t,spare.t/32,aux.t/32,empty?null:bit,gate])
    if(empty)break
    let rule=bit?p[a[0]]:[]
    pop(ref,main,wait+1);a=step(a)
    let fresh=vacant(main,a)
    for(let b of rule){if(endSlot===null)endSlot=prime(spare,aux,a);move(main,spare,aux,endSlot,fresh,b);endSlot=step(endSlot);fresh=false}
  }
  return {p,w,z,mark,boot,visits,reads,left,depth,diag}
}