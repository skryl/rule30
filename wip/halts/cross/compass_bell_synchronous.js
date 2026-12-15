(rules,mark,tape,z=0,limit=8,W=96,mode='raw',Xmax=5e8)=>{
// Absolute initial patch and unedited Rule 30 row
const c=13+26*z,C=2**(Math.floor(Math.log2(c))+1),P=rules.length
const charge=([i,o],b)=>{const a=(i===mark?[9,23]:[3,25])[+b];return o?26-a:a}
const slot=i=>[i%P,!!(i%2)], step=([i,o])=>[(i+1)%P,!o], signs=o=>o?12:1
let boot=c
for(let j=tape.length-1;j>=0;j--)boot=64*boot-charge(slot(j),tape[j])-(j+1<tape.length?charge(slot(j+1),tape[j+1])+13:0)
const width=BigInt(W),edge=150n+width,seed=5n|(0x67ed771fce0944681cc7dbab09da122a6792n<<7n)
const mask=(1n<<edge)-1n
let x=seed<<width
function evolve(n){for(let j=0;j<n;j++){x|=((x>>(width+7n))&3n)<<edge;x=(x^(x>>1n|x>>2n))&mask}}
evolve(32*boot+1)
let t=0,reads=0,least=-2,moves=0,maxTimer=0,maxDepth=0,visits=[]
const advance=n=>{if((t+=n)>Xmax)throw new Error('test budget '+JSON.stringify([t,visits]));evolve(n)}
const cell=i=>{if(i< -W)throw Error('strip exhausted');reads++;if(i>149)i=7+((i-7)%143);return Number((x>>BigInt(i+W))&1n)}
class Pin{
 constructor(start){this.i=start}
 go(n){this.i+=n;moves+=Math.abs(n);least=Math.min(least,this.i)}
 at(n=0){this.go(n);let b=cell(this.i);this.go(-n);return b}
 home(){return this.at()!==this.at(143)}
}
let probe=new Pin(-2),depth=new Pin(6),timer=new Pin(6)
const shiftFor=e=>((64*C)%13)*signs(e[1])%13
const colour=()=>{let word=0;for(let j=0;j<5;j++)word+=probe.at(9+j)<<j;return Number((0xa005000100002690047000c0003008bn>>BigInt(4*word))&15n)}
const vacant=(a,shift)=>(colour()+13-shift)%13===signs(a[1])
let minus=false
function elapsed(dir,n=32){
 advance(n)
 if(dir){
   if(timer.home())minus=(dir<0)
   timer.go(minus?-dir:dir)
   if(timer.home())minus=false
   maxTimer=Math.max(maxTimer,timer.i-6)
 }
}
function test(reset=false){
 if(reset)while(!depth.home())depth.go(-1)
 let win=true
 while(!depth.home()){
   probe.go(-1);depth.go(-1)
   if(probe.at()){win=false;break}
 }
 if(win){do{probe.go(-1)}while(!probe.at())}
 do{probe.go(1);depth.go(1)}while(!probe.at())
 maxDepth=Math.max(maxDepth,depth.i-6)
 return win
}
function hop(dir,spent=0){
 do{elapsed(dir,32-spent);spent=0}while(!test())
}
function pop(dir,old=colour(),spent=0){
 while(true){
   hop(dir,spent);spent=0
   let u=colour()
   if([1,12].includes((u+13-old)%13))return
   old=u
 }
}
function preflight(a,shift){
 test(true)
 while(!vacant(a,shift)){pop(1);a=step(a)}
 for(let n=c+1;n<C;n+=n&-n)hop(1)
 return a
}
function untilZero(){while(!timer.home())elapsed(1)}
function append(a,e,fresh,b){
 preflight(a,shiftFor(e))
 for(let i=0;i<6;i++)hop(1)
 let h=charge(e,b),M=64*(63*c-h)-(fresh?0:h+13),phase=0
 do{
  elapsed(phase<4096*C+M?-1:0)
  phase=(phase+1)%(8192*C)
 }while(!test())
 for(let i=0;i<4;i++)hop(0)
 untilZero()
}
elapsed(0)
let a=slot(0),tail=preflight(a,0)
for(let i=0;i<5;i++)hop(1)
hop(-1)
untilZero()
for(let n=0;n<limit;n++){
 test(true)
 let sh=shiftFor(tail),blank=vacant(a,sh),old=colour()
 let wait=(26-(6*(sh+signs(a[1])))%26)%26
 let strobe=t/32
 advance(wait);let bit=probe.at(17)
 advance(1);let gate=probe.at(11)
 visits.push([strobe,t,blank?null:bit,gate])
 if(blank||n+1===limit)break
 let rule=bit?rules[a[0]]:[]
 pop(0,old,wait+1)
 a=step(a)
 let fresh=vacant(a,sh)
 for(let b of rule){append(a,tail,fresh,b);tail=step(tail);fresh=false}
}
return {rules,mark,tape,z,boot,visits,reads,least,moves,maxDepth,maxTimer}
}