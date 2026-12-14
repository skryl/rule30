// Build each initial row once. The event values always come from
// ordinary Rule 30, with the smaller formulas used as cross-checks.
import {get,row} from "./engine.mjs";
import {packedOrbit} from "./weighted-engine.mjs";
import {point,finish} from "./program-trace.mjs";
import {check} from "./readback.mjs";
import data from "./returning-data.mjs";

const reverse=s=>[...s].reverse().join("");
const series=(n,f)=>Array.from({length:n},(_,i)=>f(i)).join("");

export function twowrites(p){
  if(!/^[01]{4}$/.test(p.word))throw Error("Enter four bits in A Y Z W order. Try 1000.");
  const seed=row(reverse(p.word)+"011100000010111",-9);
  const sim=packedOrbit(seed,256,-560,816);
  const events=[],steps=[];
  let [a,y,z,w]=Array.from(p.word,Number);
  for(let i=0;i<=8;i++){
    const t=i*32,name=a?"Y":"Z",other=a?"Z":"Y";
    const before=a?z:y,old=a?y:z;
    const note=i?"The selector has changed. "+other+" holds the value just written. "+name+
      " kept its previous bit. The accumulator now holds "+w+".":
      "Read the four highlighted sites from right to left. A chooses which record to change. W stores the result of a read.";
    const e=point(sim,t,t-9,4,[3,2,1,0],String(i),
      i?"Write "+other+" and read "+name:"Load both records",note,"A Y Z W");
    check(e.value===[a,y,z,w].join("")&&sim.read(t,t-5,15)===seed.data.slice(4));
    events.push(e);
    if(i===8)break;
    const out=w^before;
    steps.push({t,after:t+32,tag:"Sweep "+(i+1),result:String(out),
      reads:[[t,"Read "+other+" = "+before],[t+32,name+" "+old+" → "+(1-old)],[t+32,"W = "+w+" XOR "+before]]});
    [a,y,z,w]=[1-a,y^a,z^(1-a),out];
  }
  return finish(sim,p,events,{span:50,center:t=>t-3,
    regions:t=>[[t-9,3,"data"],[t-6,1,"pulse"]],
    schedule:["Alternate writes · result in W",steps,
      "A = 1 flips Y and reads Z. A = 0 flips Z and reads Y. Each read uses the value preserved since the preceding write."]});
}

export function routed(p){
  if(!/^[01]{2}\/[01]{2}$/.test(p.word))throw Error("Enter two command bits and two records. Try 11/01 or 10/01.");
  const [cmd,records]=p.word.split("/"),[y,z]=Array.from(records,Number);
  const seed=row("001"+z+"1"+y+"0".repeat(26)+"1"+cmd,-32);
  const sim=packedOrbit(seed,8192,-560,8750);
  const events=[],steps=[];
  const g=Number(cmd==="11"),name=g?"Y":"Z",held=g?"Z":"Y",dest=g?"W":"U";
  const offset=g?-30:-32,changed=(g?y:z)^1;
  const pair=t=>sim.cell(t,t-27)+""+sim.cell(t,t-29);
  const mark=(t,k,id,label,note,role)=>events.push(point(sim,t,t+k,1,[0],id,label,note,role));
  events.push(point(sim,0,-29,3,[2,0],"In","Load Y and Z",
    "The command at sites 1 and 2 is "+cmd+". Two records sit behind it, separated by a scratch bit.","Y Z"));
  for(let i=0;i<2;i++){
    const t=i*4096,next=t+2048,after=t+4096;
    const flag=sim.cell(t+15,t-10),old=sim.cell(t,t+offset);
    check(flag===1-g&&pair(t)===records&&pair(next)===[y^g,z^(1-g)].join("")&&pair(after)===records);
    const r=sim.cell(next+15,next+15-29),answer=sim.cell(after,after+offset);
    check(r===(g?(y^z):z)&&answer===(old^changed));
    mark(t+15,-25,"Gate","NAND selects "+name,
      "The command "+cmd+" gives NAND = "+flag+". A zero selects Y, a one selects Z.","NAND");
    events.push(point(sim,next,next-29,3,[2,0],"Write","Change "+name+", keep "+held,
      name+" has changed to "+changed+". "+held+" still holds its initial value. The next sweep uses the updated record.","Y Z"));
    mark(next+15,-29,"Read","Read the change",
      g?"The read is (NOT updated Y) XOR Z. With Z = "+z+", the physical result is "+r+".":
        "This site holds the complement of the updated Z, giving "+r+".","Read");
    mark(after,offset,"Save","Restore both records",
      "Y and Z are "+pair(after)+" again. "+dest+" holds "+old+" XOR "+changed+" = "+answer+
      ". The same command can now run again.",dest);
    steps.push({t,after,tag:"Round "+(i+1),result:String(answer),
      reads:[[t+15,"Choose "+name],[next,"Write "+changed],[next+15,"Read "+r],[after,dest+" = "+old+" XOR "+changed]]});
  }
  return finish(sim,p,events,{span:64,center:t=>t-16,
    schedule:["Two sweeps · result in "+dest,steps,
      "Try changing 11 to 10. The command selects both the record and the accumulator. Each run uses one fixed command."]});
}

// Each piece has a 46-tick orbit before contact. Choose its spatial
// spelling at tick zero by undoing its own arrival delay.
function path(key,phase,letters,times){
  let out="",elapsed=0;
  for(const [i,c] of Array.from(letters).entries()){
    const index=((key+phase-elapsed)%46+46)%46;
    out=data[c][index]+out;
    key=(key+(c==="A"?6:4)+times[i])%23;
    elapsed+=times[i];
  }
  return out;
}

function stage(p,d,phase){
  const [c,a]=p?["AD",[178,19]]:["DA",[12,185]];
  const [t,b]=d?["A",[178]]:["DDA",[12,9,172]];
  return path(3,phase,c+t,[...a,...b]);
}
function block(triple,i){
  const [p,d,u]=Array.from(triple,Number),phase=23+63*i;
  return stage(u,1-d,phase+(d?39:24))+stage(p,d,phase);
}
function tile(bit,i){
  return bit==="0"?path(19,20+24*i,"DADAD",[9,172,12,185,12]):
    path(19,20+24*i,"DAADD",[9,172,178,19,12]);
}

function train(p,paired){
  const ok=paired?/^[01]{2}\/(?:[01]{3}){1,4}$/:/^[01]{2}\/[01]{1,8}$/;
  if(!ok.test(p.word))throw Error(paired?
    "Enter a two-bit trigger and one to four triples. Try 11/010100.":
    "Enter a two-bit trigger and one to eight records. Try 11/1010.");
  const [cmd,word]=p.word.split("/"),g=parseInt(cmd,2),q=Number(g===3);
  const records=paired?word.match(/.../g):[...word];
  const build=paired?block:tile,n=records.length;
  const lead=paired?path(19,20,"DA",[9,172]):"";
  const cells=records.map(build).reverse().join("")+lead;
  const left=series(paired?46:23,i=>reverse(build(paired?"000":"0",i+n)));
  const seed=row(cells+data.gates[g],-cells.length,left,data.east);
  const stop=paired?391+n*765:210+n*390;
  const sim=packedOrbit(seed,stop,-stop-600,900);
  const events=[point(sim,0,19,252,[0,251],"In","Load the trigger",
    "Sites 19 and 270 hold the command. Only 11 enables the pulse. The records are already in place to the left.","A B")];
  check(events[0].value===cmd);
  const mark=(t,x,v,id,label,note,role)=>{
    const e=point(sim,t,x,1,[0],id,label,note,role);
    check(+e.value===v);
    events.push(e);
  };
  return {events,sim,mark,q,records};
}

export function glider(p){
  const {events,sim,mark,q,records}=train(p,false),steps=[];
  for(const [i,bit] of records.entries()){
    const t=210+390*i,x=136-133*i,d=+bit,w=q^d,v=q&d;
    const tag="Bit "+(i+1);
    mark(t,x-182,d,"Old",tag+" holds "+d,
      "The moving storage site holds the original bit. The enable is "+q+".","Old");
    check(sim.cell(t,x+75)===1-q);
    mark(t+182,x,w,"Write",q?"Toggle the record":"Keep the record",
      "Rule 30 has written "+d+" XOR "+q+" = "+w+". Two empty cells on the left let the next tick copy this result.","Write");
    mark(t+183,x-1,w,"Copy","Copy to the left",
      "One tick later the new bit appears one physical site to the left. The original value still contributes to the report.","Copy");
    mark(t+186,x+3,v,"Out","Report "+v,
      q?"The report gives the old bit. The same pulse continues to the next record.":
        "The trigger is off. This report is zero for either value of the record.","Report");
    steps.push({tag,t,after:t+186,result:String(v),reads:[[t,"Old "+d],[t+182,"Write "+w],[t+183,"Copy "+w]]});
  }
  return finish(sim,p,events,{span:300,
    schedule:["A traveling enable · gated reports",steps,
      "Compare 11 and 10. Only the first setting passes each bit to the report stream. Records continue with zeros after the displayed input."]});
}

export function seam(p){
  const {events,sim,mark,q,records}=train(p,true),steps=[];
  let t=391,edge=-255;
  for(const [i,triple] of records.entries()){
    const [a,d,u]=Array.from(triple,Number);
    for(const [c,x] of [[a,d],[u,1-d]]){
      const j=t+edge,w=c^q,v=1-(c&q),written=x^(w&q),nor=1-(x|written);
      const tag="Pair "+(steps.length+1);
      check(sim.cell(t,j-1)===1-c&&sim.cell(t,j-256)===1-x);
      mark(t,j-1,1-c,"Old",tag+" starts",
        "Read the command in reverse polarity. Its logical value is "+c+". The independent target holds "+x+".","NOT p");
      mark(t+1,j,w,"New","Change the command",
        "The command XOR the enable is "+c+" XOR "+q+" = "+w+". A second copy of this value will control a write.","Flag");
      mark(t+199,j-49,w,"Flag","Read the computed flag",
        "This copy is just inside the command record. Replacing this bit in a separate enabled run would switch the write.","Flag");
      mark(t+201,j-51,v,"Gate","Compute NAND",
        "The physical NAND has value "+v+". It reaches the edge of the target in two ticks.","NAND");
      mark(t+204,j-52,written,"Write","Write across the boundary",
        "The target "+x+(q&&w?" changes to ":" stays at ")+written+". Only an enabled flag of one toggles the target.","Write");
      mark(t+205,j-53,nor,"NOR","Read the new target",
        "The neighboring NOR reads the old and written bits. NOR("+x+", "+written+") = "+nor+".","NOR");
      steps.push({tag,t,after:t+204,result:String(written),
        reads:[[t,"Command "+c+" · old "+x],[t+199,"Flag "+w],[t+201,"NAND "+v]]});
      t+=x?375:390;
      edge-=x?497:523;
    }
    check(t===391+765*(i+1));
  }
  return finish(sim,p,events,{span:300,
    schedule:["A command and a target · written values",steps,
      "Each triple p d u sets up two pairs, p with d and u with the complement of d. The old target sets the arrival time of the second pair."]});
}

// Recover the initial signed page, 16 rays at a time, working from
// the known rail on its right. The low bit is the rightmost ray.
let inverse;
function undo(s,ticks){
  if(!inverse){
    inverse=new Uint32Array(4<<16);
    for(let i=0;i<inverse.length;i++){
      let r=i>>>16,out=0;
      for(let k=0;k<16;k++){
        const b=((i>>>k)&1)^Number(r!==0);
        out|=b<<k;
        r=((r&1)<<1)|b;
      }
      inverse[i]=out|(r<<16);
    }
  }
  check(s.length%16===0);
  const cells=Uint16Array.from(s.match(/.{16}/g),x=>parseInt(x,2));
  for(let t=ticks-1;t>=0;t--){
    let r=+data.boundary[t%310]<<16;
    for(let i=cells.length-1;i>=0;i--){
      const u=inverse[r|cells[i]];
      cells[i]=u;
      r=u&0x30000;
    }
  }
  return series(cells.length,i=>cells[i].toString(2).padStart(16,"0"));
}

function signedPage(direction,rank){
  const seed=row(data.base[direction],-39,data.wall,data.rail);
  const start=rank<0?-39+67488*rank:-39-1182*rank;
  const offset=310*rank,n=9-start;
  if(!rank)return seed;
  const body=rank<0?undo(series(n,i=>get(seed,start+i)),-offset):
    packedOrbit(seed,offset,start+offset,8+offset).read(offset,start+offset,n);
  return row(body,start+offset,data.wall,data.rail);
}

export function duplex(p){
  if(!/^(0|-?[1-4])$/.test(p.word))throw Error("Choose a starting value from −4 through 4. Try −3 and Up.");
  const b=p.state,dir=b?1:-1,initial=Number(p.word),rank=dir*initial;
  const sim=packedOrbit(signedPage(b,rank),2480,-1900,4350);
  const events=[],steps=[],hits=[],zero="11010101000";
  for(let t=0;t<=2480;t++){
    const signal=sim.read(t,-7,11);
    if(signal===zero)hits.push(t);
    check((signal===zero)===(t===-310*rank));
    if(t%310!==0)continue;
    const n=t/310,y=initial+n*dir,x=310*rank+t+3;
    const [f,e,d,c,sign,a]=Array.from(sim.read(t,x,6),Number);
    const value=c+2*d+4*(f^((b?c:1-c)&d));
    check(a===1&&sign===b&&e===0&&value===(y+16)%8);
    const note="The count is "+y+". "+(y===0?
      "All eleven fixed cells match at once. Counting continues past zero.":
      "The fixed word differs from the zero signal. The moving counter is "+(b?"adding":"subtracting")+" one every 310 ticks.");
    events.push(point(sim,t,-7,11,[0,1,2,3,4,5,6,7,8,9,10],String(n),
      y===0?"Zero signal":"Count "+y,note,"Sites −7 to 3"));
    if(n)steps.push({t:t-310,after:t,tag:"Step "+n,result:String(y).replace("-","−"),
      reads:[[t-310,"Start "+(y-dir)],[t,y===0?"Signal present":"No signal"]]});
  }
  return finish(sim,p,events,{span:62,center:()=>-2,hits,
    schedule:["Count "+(b?"up":"down")+" · fixed zero signal",steps,
      "The marker is 11010101000 at sites −7 through 3. All ticks are checked. The tiles show the count at each 310-tick boundary."]});
}
