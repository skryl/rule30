// The labels install raw source bits. No halt predicate is used here.
import {row} from "./engine.mjs";
import {unpack} from "./holly.mjs";
import {stock} from "./station-data.mjs";
import {check} from "./readback.mjs";
import {little} from "./halt.mjs";

let program;
export function scanSeed(word){
  if(!/^[01]{1,2}(?:\/[XC])?$/.test(word))
    throw Error("Enter one or two bits. Try 01/X to flip the scan contact, or 01/C to restore the write.");
  const [bits,action]=word.split("/"),[a,b]=bits.padEnd(2,"0");
  if(action==="C"&&a!=="0")throw Error("A veto needs an incoming packet. Try 01/C.");
  const labels="000"+a+b+(b^1)+a.repeat(9)+"00000";
  const raw=[...labels].reverse().map(v=>stock.packets[+v]).join("");
  const prefix=program??=unpack(stock.base,stock.size)+stock.right.at(-1)+stock.right.repeat(6);
  const seed=row(prefix+raw+stock.header,42,stock.left,stock.right);
  const edits=new Map();
  if(action==="X")edits.set(14510,141153);
  if(action==="C")edits.set(458588,5);
  return {seed,bits,edits,links:3442,period:26,write:19,pin:5,
    trigger:458588,target:458661,end:458687,scan:true,
    coded:false,fast:false,extra:0,cancel:action==="C",invert:action==="X"};
}

export function scanOrigin(sim,cfg,note){
  const {bits,invert}=cfg;
  const x=141153,station=x-147-2;
  const slot=(t,j)=>sim.cell(t,j+2)?sim.read(t,j,2):"";
  const incoming=[0,510].map(j=>station-794+46-j);
  const expected=(bits[0]==="1"?"11":"")+(bits[1]==="1"?"00":"");
  note(0,131092,6,[0,4,5],"Load","Encode "+bits+" for the table (11, 00)",
    "Twenty fixed-size records encode two raw input positions. The western program is identical for all six example tapes.","Record");
  const pending=incoming.map(j=>slot(46,j));
  note(46,incoming[0],3,[0,1,2],"FIFO","Pending tape "+(pending.join("")||"ε"),
    "Both slots exist at once. The third bit indicates occupancy. The second slot is 510 sites farther west.","First slot");
  const read=[];
  for(const [i,t] of [794,1304].entries()){
    const raw=sim.read(t,station,3),high=raw[2]==="1";
    note(t,station,3,[0,2],"Slot "+(i+1),high?"Read the first "+raw[0]:"Vacant slot",
      "The same station accepts each pair. If the occupancy bit is high, look again here six ticks later.","Bit and flag");
    const next=sim.cell(t+6,station);
    read.push(high?raw[0]+next:"");
    if(high)note(t+6,station,1,[0],"Bit","Read the second "+next,
      "The same cell now holds the other letter of the pair.","FIFO read");
  }
  check(expected===pending.join("")&&read.every((w,i)=>w===pending[i]));
  const raw=sim.cell(14510,x);
  check(sim.read(14510,x-30,30)===little(0x1810d0c7,30));
  const value=raw^Number(invert);
  note(14510,x,1,[0],"Contact",invert?"Flip the scan decision":"The scan produces "+raw,
    (invert?"Immediately after the sample, invert just this site. ":"")+
    "Zero launches a packet. One locks the sender. Every receiver lap so far has written 11.","Raw decision");
  const send=value===0;
  for(const i of [0,1720,3440]){
    const t=14582+129*i,j=41*(3442-i)+1;
    const packet=sim.read(t,j,16)===little(0xadb,16);
    if(send)check(packet);
    note(t,j,16,Array.from({length:16},(_,k)=>k),i?"Link "+i:"Send",
      packet?"Arrival at "+(j-1):"Station "+(j-1)+" waits",
      "The packet moves west by 41 sites every 129 ticks. The clock keeps cycling at site −26.","Link");
  }
  return {raw,value,send,pending:expected,read};
}
