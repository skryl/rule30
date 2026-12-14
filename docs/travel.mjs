import {pairSeed} from "./front_pair.mjs";
import {norSeed} from "./front_nor.mjs";
import {packedOrbit} from "./weighted-engine.mjs";
import {point,finish} from "./program-trace.mjs";

const check=ok=>{if(!ok)throw Error("The traveling register failed its next gate check.");};
const pair=(x,y)=>String(x)+y;

export function travel(p){
  const input=p.state.toString(2).padStart(2,"0"),ops=p.word;
  if(p.mode==="frontnor")return nor(p,input);
  if(!/^[NT]{1,10}$/.test(ops))throw Error("Enter one to ten commands. Use N for NAND and T for toggle.");
  const seed=pairSeed(ops,input);
  const end=687+[...ops].reduce((a,c)=>a+(c==="N"?1560:195),0);
  const sim=packedOrbit(seed,end,-403*ops.length-580,792);
  check(sim.cell(0,175)===+input[0]&&sim.cell(0,177)===+input[1]);
  const events=[point(sim,0,175,3,[0,2],"In","Start two independent bits",
    "Sites 175 and 177 supply X and Y. Only those two sites change when you choose new inputs. The command sequence is already present.","X · Y")];
  const history=[];
  let t=687,j=0;
  for(let i=0;i<=ops.length;i++){
    const x=sim.cell(t,j),y=sim.cell(t,j+34),op=ops[i];
    check(i?pair(x,y)===history.at(-1).out:pair(x,y)===input);
    const label=op==="N"?"NAND and shift":op?"Toggle Y":"Read the two registers";
    let info="The last command has finished. This finite row reproduces the selected number of operations.";
    if(op){
      const toggle=op==="T",control=sim.cell(t,j-29);
      check(control===+toggle);
      const out=toggle?pair(x,1-y):pair(1-(x&y),x);
      history.push({t,site:j,op,x,y,out});
      info=toggle?`A 1 at site ${j-29} tells the circuit to keep X and invert Y. Read ${out} at the next pair. This command takes 195 ticks.`:
        `Site ${j-29} supplies 0. NAND(${x}, ${y}) becomes the new X. This X, ${x}, becomes Y. Read ${out} after 1,560 ticks.`;
    }
    events.push(point(sim,t,j,35,[0,34],op??"Out",label,info,"X · Y"));
    t+=op==="N"?1560:195;j-=op==="N"?403:48;
  }
  return finish(sim,p,events,{span:118,history});
}

function nor(p,input){
  if(!/^[01]{1,8}$/.test(p.word))throw Error("Supply one to eight binary operands.");
  const seed=norSeed(p.word,input),n=p.word.length;
  const sim=packedOrbit(seed,1943+1950*n,-1100-518*n,550);
  const events=[point(sim,0,-20,4,[3,0],"In","NAND comes first",
    "Choose the two inputs at −17 and −20. Their NAND will be delivered directly to the first NOR gate.","X · Y")];
  check(events[0].value===input);
  const sequence=[];
  let expected=1-(+input[0]&+input[1]);
  for(let i=0;i<=n;i++){
    const t=1943+1950*i,j=-513-518*i,x=sim.cell(t,j);
    check(x===expected);
    if(i===n){
      events.push(point(sim,t,j,1,[0],"Out","The final NOR result",
        "This finite input has delivered the selected number of gates. A repeating input stream can supply the chain indefinitely.","Output"));
      break;
    }
    const b=sim.cell(t,j-2),m=sim.cell(t+780,j-211);
    check(b===+p.word[i]&&m===(x|b));
    expected=1-m;
    events.push(point(sim,t,j-2,3,[2,0],"N"+(i+1),"Read two inputs",
      `The ${i?"last NOR":"initial NAND"} supplied ${x}. The bit two sites to its left is ${b}. They feed the same OR gate.`,"State · input"));
    events.push(point(sim,t+780,j-211,1,[0],"OR","The intermediate OR",
      `The OR result ${m} is at site ${j-211}. In 1,170 more ticks its complement ${expected} will be the next state.`,"OR"));
    sequence.push({t,j,x,b,m,next:expected});
  }
  return finish(sim,p,events,{span:98,sequence});
}
