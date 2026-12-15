// Complete sparse-tag input compiler for the browser. A size cap limits
// the replay cost. No tag trajectory or population test selects the seed.
import {row} from "./engine.mjs";
import {packedOrbit} from "./weighted-engine.mjs";
import {point} from "./program-trace.mjs";
import {lesson,taps,scan,little} from "./halt.mjs";
import {check} from "./readback.mjs";

function route(x,seed){
  let parity=0,out="";
  for(let i=x.length-1;i>=0;i--){
    out=parity+out;
    parity^=Number(x[i]==="D");
  }
  return (parity?[...seed].map(b=>1-b).join(""):seed)+out;
}
function fields(w){
  const rows=[],writes={1:"D",7:"U",8:"D",10:"E"};
  let line="";
  for(let i=0;i<w.length;i++){
    if(i%14===3)rows.push("1"+w[i]);
    if(w[i]==="1")line+=writes[i%14]||"";
  }
  let q=w.length%14;
  if(q%7){
    for(const x of line){
      const j=(17-q)%14;
      if(j<7)rows.push("1"+Number(j==={U:0,D:1,E:3}[x]));
      q=(q+7)%14;
    }
  }else if(line.includes("E")){
    const parts=line.split("E"),front=parts.shift(),back=parts.pop();
    rows.push(route(front,(q?"":"1")+route(back,"0").repeat(2)));
    for(const x of parts)rows.push(route(x,"0"));
  }
  return {rows,line};
}

const clock="11230032112121302",tail="00101111110010100101001110";
const header=tail.repeat(9).slice(0,89)+"1"+tail.repeat(9).slice(90);
const inverse=new Uint16Array(1024);
for(let i=0;i<1024;i++){
  let x=i>>>8,out=0;
  for(let j=0;j<8;j++){
    const b=(i>>>j&1)^Number(x!==0);
    out|=b<<j;
    x=(2*x+b)&3;
  }
  inverse[i]=out|x<<8;
}

// The two words of period 828 from HiddenTile.Pace, lowest site first.
const blocks=[
  little(0x71b9d6bc6e75af152e213d4b884f7b2ad352cab4d471b436b26d0daf150e2118cb884f52eaf3d4bab4d4b294fd1ca50d471b4351c6e78af150e2118cb884f52e213decab4d4b294fd1ca50d4729436bc6e78af150e2118cb884632ead3decab4d4b294fd1ca53f4n,828).repeat(10),
  little(0x71b9d6bc6e75af152e213d4b884f7b2ad352cab4d471b436b26d0daf150e2118c3884f7b82d3dee0b4d47294351ca50daf1b9e2bc6e7884f52eaf3d4bab4d4b294fd2ca50dac9b9d6b26e7884632e2118cb884632e2118cb884632ead3decab4d4b294fd1ca53f4n,828).repeat(10),
];

// Only the closest 640 sites west of the timing stripe can enter the
// displayed cone. Each inverse byte depends solely on earlier bytes.
function seed(data,ticks){
  const n=data.length,k=Math.ceil(n/2),width=Math.min(640,3*ticks+8);
  const buf=new Uint8Array(Math.ceil(width/8)).fill(85);
  buf[0]=127;
  for(let i=ticks-1;i>=0;i--){
    let carry=Number(clock[i%17])<<8;
    for(let j=0;j<buf.length;j++){
      const value=inverse[carry|buf[j]];
      buf[j]=value;
      carry=value&768;
    }
  }
  const west=Array.from(buf.reverse(),x=>x.toString(2).padStart(8,"0")).join("").slice(-width);
  const pad=tail.slice(-2)+tail.repeat(3*(17*k+2));
  return row(west+pad+[...data].reverse().map(b=>blocks[b]).join("")+header,-ticks-width,"10",tail);
}

export function sparse(p){
  if(!/^(?:-|[01]{1,56})$/.test(p.word))throw Error("Enter a binary tape of up to 56 bits, or − for empty.");
  const w=p.word==="-"?"":p.word;
  const {rows,line}=fields(w);
  const data=rows.map(r=>[...r].map(a=>[...r].map(b=>a^b).join("")).join("")).join("");
  const n=data.length;
  if(n>20)throw Error("This tape needs "+n+" packets. The browser limit is 20. Try 01, 00000000001000 or 01000000001000.");
  const d=90+1140*n,ticks=68+7140*n+1326*Math.ceil(n/2);
  const sim=packedOrbit(seed(data,ticks),ticks+1,-540,d+646);
  const first=scan(sim,-12,"0010101101010");
  const events=[point(sim,0,d+89,1,[0],"Start","Launch a pulse",
    "First pass writes "+(line||"nothing")+". The installer lays out "+n+
    " packets for the sign lists "+(rows.join(", ")||"∅")+". The one here starts a physical pulse.","Start cell")];
  let t=68;
  if(n)for(let j=0;j<=n;j++){
    const site=d-8280*j+t;
    check(sim.read(t,site,13)===little(0xad4,13));
    events.push(point(sim,t,site,13,taps(13),j?"Read":"Enter",j?"Packet "+j+" · "+data[j-1]:"The pulse enters",
      (j?"The pulse took "+(data[j-1]==="1"?"7,310":"7,140")+" ticks to cross the last packet. ":
        "A 13-cell marker enters the data. ")+
      (j===n?"All packets have been read. The timing stripe controls which arrivals reach the detector.":
      "The unread packets are intact. The same marker returns after each one."),"Pulse"));
    t+=data[j]==="1"?7310:7140;
  }
  events.push(point(sim,first??ticks+1,-12,13,taps(13),first?"Alarm":"Quiet",first?"First match at the detector":"The opening closes",
    first?"Fewer than half the packets represent one. At least one sign list is unbalanced, so this input reaches a marked command.":
    "The comparison missed its opening. A stable alternating region blocks the detector forever. The source never marks.","Sites −12 to 0"));
  return lesson(sim,p,events,undefined,"One comparison for the whole tape",
    "The input compiler prepares pairwise XORs. Rule 30 tests the population. A separate interpreter is unnecessary for detection.",
    {first,data,line,rows,ticks});
}
