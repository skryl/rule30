// One initialization, then only Rule 30. An optional diagnostic flips
// one physical cell after sampling it. All displayed bits are raw.
import {row} from "./engine.mjs";
import {packedOrbit} from "./weighted-engine.mjs";
import {point,finish} from "./program-trace.mjs";
import {check} from "./readback.mjs";

const bits=(value,width=1)=>[...value.toString(2).padStart(width,"0")].reverse().join("");
const period=bits(0x616731d99ced277392fc8e7f03e9c0c217n,137);
const left=[...period].reverse().join("");
const head=bits(0x2a9c7f2an,30),frame=bits(0x3810bfc4e70fdffcn,62);

export function writeback(p){
  if(!/^[01]{2}$/.test(p.word))throw Error("Enter A and B as two bits. Try 10 or 11.");
  const [a,b]=[...p.word].map(Number),payload=0x715a24n+BigInt(a+2*b);
  const seed=row(head+frame+bits(payload),19,left),edit=p.state?[11,109]:[22,113];
  const sim=packedOrbit(seed,520,-340,330,p.flip?new Map([edit]):undefined);
  const events=[],put=(...args)=>events.push(point(sim,...args));
  const nand=sim.cell(11,109),written=sim.cell(22,113);
  const rearmed=sim.read(22,51,62)===frame,reset=sim.read(44,53,62)===frame;
  const altered=t=>p.flip&&edit[0]===t;
  const held=written^Number(altered(22));
  check(nand===1-(a&b)&&sim.cell(11,108)===nand);
  check(written===(a&(nand^Number(altered(11)))));
  if(!altered(11)||p.word==="10")check(rearmed&&reset===!held);

  put(0,111,2,[0,1],"In","Two independent input bits",
    "A and B are the first two cells of memory. The controller occupies the 92 sites immediately to their left.","A B");
  put(11,108,2,[0,1],"N","Two copies of NAND",
    `Both cells are ${nand}. `+(altered(11)?
      "The diagnostic changes just the right copy after this reading.":"Site 109 helps determine the first memory cell after the write."),"Sites 108, 109");
  put(22,113,1,[0],"W",rearmed?"The controller resets":"The first reset fails",
    (rearmed?"All 92 controller cells match again, two sites to the right. ":"The edit also changed the controller. ")+
    (altered(22)?`The diagnostic now changes this single cell from ${written} to ${held}.`:
      `The first cell of the new word holds ${written}. It came from A AND the right gate output.`),"Written bit");
  put(33,106,8,[4,5],"Read","The next pass reads the new word",
    rearmed?`The stored bit was ${held}. The reader has now computed a new eight-cell instruction. The green cells occupy the same positions as the earlier NAND pair.`:
      "The controller was disturbed at the first gate. Compare this byte with the ordinary run.","Control pair");
  put(44,53,62,[57],"Test",reset?"The second reset succeeds":"The second reset fails",
    (reset?"All 62 frame cells match. ":"At least one frame cell differs. ")+
    "The green cell is site 110. The reset test compares the full strip. A failed reset alone does not guarantee a report.","Site 110");

  let escape=null,turn=null,first=null;
  for(let n=4;11*(n+1)<=520;n++){
    const t=11*n,j=19+n;
    check(sim.read(t,j,30)===head);
    if(sim.read(t,j+30,2)==="01"){escape={t,site:j+30};break;}
    if(sim.cell(t+11,j+27)){turn={t:t+11,site:j+27};break;}
  }
  for(let t=0;t<=520;t++)if(sim.cell(t,-137)!==sim.cell(t,0)){first=t;break;}
  check((!!escape)!==(!!turn)&&!!turn===(first!==null));
  if(!p.flip)check(first===(p.word==="10"?351:null));
  if(escape){
    put(escape.t,escape.site,2,[0,1],"End","Permanent silence",
      "The first two word cells now read 01 in site order. This pair keeps the reader moving right forever. The two fixed sites have matched at every tick and will keep matching.","First pair");
  }else{
    put(turn.t,turn.site,1,[0],"Turn","The reader turns back",
      "The moving head has selected the return path. A signal now travels left toward the stationary observer.","Decision");
    put(first,-137,138,[0,137],"End","The first report",
      "Sites −137 and 0 differ for the first time. The simulator compared these two cells at every tick.","Fixed sites");
  }
  const stages=[
    {t:0,after:11,tag:"Gate",reads:[[0,`A = ${a}, B = ${b}`]],result:nand},
    {t:11,after:22,tag:"Write",reads:[[11,`NAND = ${nand}`]],result:written},
    {t:22,after:44,tag:"Next pass",reads:[[22,`Site 113 = ${written}`],[33,"Read the new word"]],result:sim.cell(44,110)}
  ];
  const focus=e=>e.tick===first?-69:e.site+e.taps[0];
  const center=t=>{
    const i=events.findLastIndex(e=>e.tick<=t),a=events[i],b=events[i+1];
    return Math.round(focus(a)+(b?(focus(b)-focus(a))*(t-a.tick)/(b.tick-a.tick):0));
  };
  return finish(sim,p,events,{span:162,center,edit,comparison:p.state?22:44,
    writeback:{rearmed,reset,nand,written,first,escape,turn},
    schedule:["A gate, a write and another read",stages,
      "Select a stage to see its output. The last stage samples site 110, one of the 62 cells tested for reset."]});
}
