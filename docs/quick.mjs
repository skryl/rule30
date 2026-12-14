// A stationary eight-tick clock. Each detector reads the packed orbit
// directly. The derived truth tables below only check the physical cells.
import {GATES,row} from "./engine.mjs";
import {packedOrbit} from "./weighted-engine.mjs";
import {point,finish} from "./program-trace.mjs";
import * as data from "./controller-data.mjs";

const little=x=>[...x.toString(2)].reverse().join("");
const check=ok=>{if(!ok)throw Error("An eight-tick clock check failed.");};
const gate=word=>{
  if(!/^[0-9a-f]$/i.test(word))throw Error("Choose one hexadecimal opcode from 0 through F.");
  return parseInt(word,16);
};
const clock=x=>row("11010101"+little(x),-7,"1011111");

function sample(sim,t,j=0,edit=false){
  const raw=sim.read(t,j+1,5),[q,r,a,b,c]=[...raw].map(Number);
  const send=!!(q&&!a&&(b||c)),sum=q&(a^(b|c));
  const mid=sim.cell(t+4,j+2),next=sim.cell(t+8,j+1);
  check(r===q&&(q||!a)&&next===sim.cell(t+8,j+2));
  check(next===(1-(q&!a&!b&c)^edit));
  if(send)check(mid===b&&next===(b^edit));
  check(sim.read(t+7,j,3)==="00"+next);
  for(let d=0;d<8;d++){
    check((sim.read(t+d,j-1,3)==="111")===(d===6&&!!sum));
    check((sim.read(t+d,j,3)==="000")===(d===7&&!next));
  }
  return {t,raw,q,a,b,c,mid,send,sum,next};
}

export function periodic(p){
  const manual=p.mode==="quick",chain=p.mode==="chain8";
  const g=manual||chain?7:gate(p.word),[a,b,c]=[...p.state.toString(2).padStart(3,"0")].map(Number);
  let word;
  if(manual){
    if(!/^[0-9a-f]{1,16}$/i.test(p.word))throw Error("Use 1 to 16 hexadecimal digits.");
    word=BigInt("0x"+p.word);
    if(![0,3,7].includes(Number(word%8n)))throw Error("The last hex digit must be 0, 3, 7, 8, B or F.");
  }else if(chain){
    if(!/^[01]{3}$/.test(p.word))throw Error("Enter the three bits A, B and C.");
    const [i,j,k]=[...p.word].map(Number);
    word=132619|(i<<4)|(j<<11)|((1-k)<<16);
  }else word=data.clock[g]|(a<<21)|(b<<22)|(c<<4);
  const n=manual?26:chain?4:9;
  const seed=clock(word);
  let sim=packedOrbit(seed,8*n,-546,546);
  const events=[],samples=[];
  let edit;
  for(let i=0;i<n;i++){
    let r=sample(sim,8*i);
    if(manual&&r.send&&!edit){
      edit=[r.t+4,2];
      if(p.flip){
        sim=packedOrbit(seed,8*n,-546,546,new Map([edit]));
        r=sample(sim,r.t,0,true);
      }
    }
    samples.push(r);
    if(i>=16)check(samples.slice(-17).some(x=>x.send));
    if(i>=8)check(!samples.slice(-9).every(x=>x.sum));
  }
  if(manual){
    const first=samples.findIndex(r=>r.send);
    check(first>=0&&first<17);
    for(const [i,r] of samples.entries()){
      const t=r.t;
      events.push(point(sim,t,1,5,[0,2,3,4],i,r.send?"Transfer begins":"Clock ready",
        r.send?`The register is one, A is zero and at least one of B or C is one. Site 4 holds B = ${r.b}. Follow it to site 2.`:
        `The two copies agree. The right three cells supply the operand ${+(!r.a&&!r.b&&r.c)}. This round uses the regular NAND rule.`,"Q · A B C"));
      if(i!==first)continue;
      events.push(point(sim,t+4,2,1,[0],"B","Capture at site 2",
        p.flip?"The comparison flips site 2 just after this sample. The next register should carry the opposite bit.":
        "This is the bit from site 4, now on its way to both copies of the register. Try Flip one cell.","Captured B"));
      events.push(point(sim,t+6,-1,3,[0,1,2],"Σ","Sum detected",
        "Three ones at −1, 0 and 1 mark a high sum. This signal survives the comparison edit.","Sum marker"));
      events.push(point(sim,t+7,0,3,[0,1,2],"N",r.next?"No alarm":"Zero alarm",
        "Three zeros at 0, 1 and 2 mean the next register value is zero. The next tick finishes the transfer.","NAND marker"));
    }
  }else{
    const [i,j,k]=chain?[...p.word].map(Number):[a,b,c],v=g>>(i+2*j)&1;
    const t=8*(n-1);
    events.push(point(sim,0,5,chain?13:19,chain?[0,7,12]:[17,18,0],"In","Three inputs",
      chain?"The first two cells supply A and B. Site 17 supplies the complement of C. No later input is needed.":
      `Sites 22 and 23 hold A and B for ${GATES[g].name}. Input C at site 5 will be used by the following NAND.`,chain?"A · B · ¬C":"A · B · C"));
    for(const r of samples.slice(1,-1)){
      events.push(point(sim,r.t,1,5,[0,1],r.t/8,"Clock step",
        "Both copies are ready together every eight ticks. The right word supplies the inputs over time.","Register"));
    }
    const r=samples.at(-1);
    check(v===r.q&&+(!r.a&&!r.b&&r.c)===k&&r.next===1-(v&k));
    events.push(point(sim,t-1,0,3,[0,1,2],"G",v?"No zero alarm":"First result is 0",
      "A 000 marker on this phase reports that the gate produced zero.","Detector"));
    events.push(point(sim,t,1,5,[0,1],"Use","Use the result",
      `Both cells hold ${GATES[g].name}(${i}, ${j}) = ${v}. The next three cells encode ${k} for the next NAND.`,"Register"));
    events.push(point(sim,t+7,0,3,[0,1,2],"N",r.next?"NAND gives one":"NAND gives zero",
      `The 000 detector reports exactly when NAND(${v}, ${k}) = 0.`,"Detector"));
  }
  events.push(point(sim,n*8,1,2,[0,1],"Out","Register ready",
    "The two copies agree again. The clock can keep updating them indefinitely.","Register"));
  return finish(sim,p,events,{span:65,edit,comparison:edit?edit[0]+4:undefined,samples,center:()=>7});
}

export function choice(p){
  const g=gate(p.word),a=p.state>>1,b=p.state&1,west=g>>(a+2*b)&1;
  const start=57,j=west?8:15,end=start+8*26;
  const word=(data.choice[g]<<1)|(a<<14)|(b<<15);
  const seed=row("0"+little(word),0,"1100100");
  const sim=packedOrbit(seed,end,-546,546);
  const events=[point(sim,0,15,2,[0,1],"In",GATES[g].name+" inputs",
    "The result chooses the active station. One selects the west and zero selects the east. Watch both locations from the start.","A · B")];
  const lamps=[],samples=[];
  for(let t=0;t<=end;t++){
    const left=sim.read(t,5,5)==="00111",right=sim.read(t,4,13)==="0011011000111";
    check(!(west?right:left));
    if(left||right)lamps.push(t);
  }
  for(let k=0;k<26;k++){
    const t=start+8*k,r=sample(sim,t,j);
    check(lamps.includes(t+6)===!!r.sum);
    samples.push(r);
    if(k>=16)check(samples.slice(-17).some(x=>x.send));
    if(k===0||r.send)events.push(point(sim,t,j+1,5,[0,3],k,k?"Copy at station":west?"West station":"East station",
      `The clock now runs at site ${j}. ${r.send?"B is being transferred into both register cells.":"It takes eight ticks to compute the next register."}`,"Q · B"));
  }
  for(const t of lamps)events.push(point(sim,t,west?5:4,west?5:13,[0,1,2],"On",west?"West signal":"East signal",
    `Only the ${west?"west":"east"} pattern appears. All ${west?5:13} sites must match. The other station stays silent at every tick.`,"First three"));
  events.sort((x,y)=>x.tick-y.tick);
  events.push(point(sim,end,j+1,2,[0,1],"Q","Clock continues",
    "Both cells are ready. More transfers and more signals must follow, even with arbitrary extra input farther right.","Register"));
  return finish(sim,p,events,{span:65,lamps,west,samples,center:()=>11});
}
