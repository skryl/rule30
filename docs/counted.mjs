import {row,GATES} from "./engine.mjs";
import {trit} from "./memory-data.mjs";
import {packedOrbit} from "./weighted-engine.mjs";
import {A,B,compileTrit} from "./packet-engine.mjs";
import {point,finish} from "./program-trace.mjs";
import {check,gate} from "./readback.mjs";

const reverse=s=>[...s].reverse().join("");
const names="ABM", acts=[[1,0,2],[0,2,1],[1,2,1]], labels=["Swap 0 and 1","Swap 1 and 2","Merge 0 and 2"];
const spec={commands:Object.fromEntries(acts.map((f,i)=>[names[i],[null,f]]))};
const bridge=B+B+A+A+B+"0";
const block="000100111110";
const pulse="00101011";
export const loadLayout=[9,45,1085,2179,15,7,221,191,139,7307,61,1163,1215,1095,195,1];

// Compute the final receiver from periodic columns, then run its 21-cell
// linker backwards. Cells at the near end of the receiver come first.
function terminal(width) {
  let a=99007,b=64640,cells=[];
  for(let i=0;i<width;i++){
    cells.push(a&1);
    [a,b]=[((a>>>1)|((a&1)<<16))^(a|b),a];
  }
  for(const c of reverse("110100100010001011111")){
    let x=+c,y=0;
    cells=cells.map(v=>{
      const t=x;
      [x,y]=[v^(x|y),x];
      return t;
    });
  }
  return cells;
}

// In the right-moving frame each receiver cell satisfies
// u(t+1) = u(t) XOR (a(t) OR b(t)). A column is the suffix XOR of
// that right pair, starting from the terminal cell. Compile it in parallel.
const receivers=new Map();
function receiver(ticks,width){
  if(receivers.has(ticks))return receivers.get(ticks);
  const mask=(1n<<BigInt(ticks))-1n;
  let a=0n,b=0n;
  for(let t=0;t<ticks;t++){
    const v=0xe659b0>>2*(t%12);
    if(v&1)a|=1n<<BigInt(t);
    if(v&2)b|=1n<<BigInt(t);
  }
  const result=terminal(width).map(bit=>{
    let x=a|b;
    for(let k=1;k<ticks;k*=2)x^=x>>BigInt(k);
    [a,b]=[bit?x^mask:x,a];
    return Number(a&1n);
  }).reverse().join("");
  receivers.set(ticks,result);
  return result;
}

export function counted(p){
  const fields=p.word.match(/^(0|[1-9]|1[0-6])\/([0-9A-F])\/([012])(?:\/([ABM]{1,9}))?$/);
  if(!fields)throw Error("Try 2/6/2 or 2/6/2/ABM. Enter distance 0–16, gate 0–F, accepting state 0–2 and up to nine optional commands.");
  const [,distance,gcode,accept,ops=""]=fields,n=+distance,g=parseInt(gcode,16);
  const long=p.state>>2,a=p.state>>1&1,b=p.state&1,q=gate(g,a,b);
  const guard=compileTrit(spec,[0,1,2].map(i=>+(i===+accept))).join("");
  const padding=Math.ceil(Math.max(0,784+60*n-110*(ops.length+guard.length))/220);
  const program=ops+guard+"AA".repeat(padding),lead=long?"":"AA",all=lead+program;
  const sync=60*n+564,d=sync+216*program.length,stop=d+21,end=stop+34;
  const f=1-d,head=f+326*all.length,steps=n+(long?8:1),depth=7*steps+2+long;
  const release=60*steps+(long?84:72),join=1+110*program.length;
  const first=-end-550,packets=[...all].reverse().map(c=>trit.packets[names.indexOf(c)]).join("");
  const payload=reverse((loadLayout[g]|a<<8|b<<9).toString(2));
  const initial=receiver(d,f-first)+packets+bridge+block.repeat(depth)+payload;
  const seed=row(initial,first);
  const signal=k=>head+60*k+89+12*(depth-7*k)+3;
  const change=Math.min(2,steps-1),canFlip=change>0,edit=[60*change,signal(change)];
  if(p.flip&&!canFlip)throw Error("Increase the distance to 1 to make room for the diagnostic change.");
  const sim=packedOrbit(seed,end,-550,signal(0)+550,p.flip?new Map([edit]):undefined);
  const events=[],registers=[],hits=[];
  const put=(...args)=>events.push(point(sim,...args));
  check(sim.read(0,signal(0)+5,2)===""+a+b&&sim.read(0,head,89)===bridge);
  put(0,signal(0)+5,2,[0,1],"AB","Two literal cells",
    `${GATES[g].name} reads ${a} and ${b}. The ${long?"long":"short"} route has ${depth} blocks between these inputs and the command stream.`,"Inputs");
  for(let k=1;k<=steps;k++){
    const t=60*k,x=signal(k),count=depth-7*k;
    check(sim.read(t,head+t,89)===bridge&&sim.read(t,head+t+89,12*count)===block.repeat(count));
    check(sim.cell(t,x)===(q^Number(p.flip&&k>change)));
    const note=p.flip&&k===change?" The comparison flips this cell after this sample.":p.flip&&k===change+1?" The single change has reached this checkpoint.":"";
    put(t,x-3,13,[3],k,k===1?"The gate has run":count+" blocks left",
      `The connector passes five blocks while the payload crosses two. Site ${x} carries the bit. ${count} complete blocks remain.${note}`,"Carried bit");
  }

  let state=q^Number(p.flip)?1:2*long;
  for(let k=0;k<=all.length;k++){
    const t=release+216*k,x=head+release-110*k,c=names.indexOf(all[k-1]);
    if(k)state=acts[c][state];
    const i=k-lead.length;
    const event=point(sim,t,x,16,[1,5,8],"T"+k,
      !i?"The two routes meet":!k?"Load the register":labels[c],
      !i?`Both routes reach site ${x} now. State ${state} is ready for the shared program. Switch routes to compare this same instant.`:
      !k?"Two blocks convert the bit into a trit. A pair of swaps will spend the extra 432 ticks and recover the same state.":
      i<0?"This swap tracks the delay on the longer route. The next swap undoes it.":
      i<=ops.length?`Instruction ${all[k-1]} leaves the register in state ${state}. Each command moves the reading position 110 sites to the left.`:
      i<=ops.length+guard.length?`The classifier accepts state ${accept}. It uses the same commands whichever route the input took.`:
      "This swap belongs to a cancelling pair. The pair keeps the detector quiet until the answer arrives.","Trit");
    const read=trit.states.indexOf(event.raw);
    check(read===state);
    event.value=String(read);
    events.push(event);registers.push({t,x,state:read,i,op:all[k-1]});
  }
  check(registers.find(r=>!r.i).x===join&&registers.at(-1).x===1);
  for(let t=0;t<=end;t++)if(sim.read(t,-6,8)===pulse)hits.push(t);
  check(hits.join()===(state?[stop,stop+17,end]:[]).join());
  for(const t of [stop,stop+17,end]){
    const e=point(sim,t,-6,8,[],t===stop?"?":"+17",state?(t===stop?"First pulse":"Repeat pulse"):"Silent forever",
      state?"All eight cells match 00101011. The same pattern returns every 17 ticks.":
      "These eight cells miss the pattern 00101011. The proof covers every later tick, including all the gaps between samples.","Pulse");
    e.value=String(+(e.raw===pulse));events.push(e);
  }
  return finish(sim,p,events,{span:104,edit,canFlip,comparison:sync,
    route:{long,sync,stop,release,join,steps,program,ops,guard,padding,depth,registers,hits,head}});
}
