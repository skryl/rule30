import {row} from "./engine.mjs";
import {point,finish} from "./program-trace.mjs";
import {packedOrbit} from "./weighted-engine.mjs";
import {compile,cost,detector,program} from "./commands.mjs";
import {check} from "./readback.mjs";
import {final} from "./controller-data.mjs";

const little=x=>[...x.toString(2)].reverse().join("");
const blocks=(v,n)=>little(v).padEnd(n,"0");
const pat15=blocks(16332,15),pat12=blocks(1992,12);
const wall="000110011111111";
const pack=(n,x,pat)=>BigInt("0b"+x.toString(2)+[...pat].reverse().join("").repeat(n));
function count(sim,t,pattern,d){
  let c=0;
  while(c<=d&&sim.read(t,1+c*pattern.length,pattern.length)===pattern)c++;
  return c;
}
const group=[9,5,12,1,4,15,5,2,4,1,0,1,3,3,3,3];

export function slowdown(p){
  const stagger=p.mode==="stagger",auto=p.mode==="rhythm";
  const f=p.word.match(/^([1-9]|[12][0-9]|3[0-6])(?:\/([01?-]{1,8}))?$/);
  if(!f||+f[1]<(auto?4:stagger?6:7)||auto&&f[2])throw Error(auto?
    "Enter 4–36 blocks. To change the last timing bit use 13, 24 or 35 and inputs other than 11.":
    `Choose ${stagger?6:7}–36 blocks. Add up to eight commands after /. Try ${stagger?"8":"10/1?"}.`);
  const [,rd,ops=""]=f,d=+rd;
  const a=p.state>>(stagger?2:1),b=p.state>>(stagger?1:0)&1,c=p.state&1;
  const q=a&b;
  const x=stagger?pack(d+8,32254866|a|b<<2|c<<15,pat12):pack(d,1|a<<1|b<<2,pat15);
  const cmds=auto?null:(stagger?Array(10*(d+8)-1).fill(2).concat([3],group):
    Array(4*d).fill([2,3,0,0]).flat().concat([6,1,2,0,0,1,5,3,3])).concat(program(ops),final);
  const end=auto?63*d+8:cost(cmds);
  const seed=auto?row("0"+little(x),0,[...wall].reverse().join("")):compile(cmds,x,end+600,"");
  const cut=Math.min(2,d-6);
  const canFlip=auto?!q&&d%11===2:stagger?!!a:true;
  if(p.flip&&!canFlip)throw Error("Use the default input to change the timing bit.");
  const edit=auto?[63*d-81,29]:stagger?[240+30*cut,1+12*(d-cut)]:[27,15*d-7];
  const sim=packedOrbit(seed,end,-550,1320,p.flip?new Map([edit]):undefined);
  const {first,locked}=detector(sim,end),events=[],timing=[];
  const put=(...args)=>{const e=point(sim,...args);events.push(e);return e;};
  const load=stagger?30*d+328:36*d+30;
  let result,comparison=load;
  if(stagger){
    const chooseHigh=a^Number(p.flip);
    const start=1+12*(d+8);
    put(0,start,16,[0,2,15],"ABC","Load a selector and two bits",
      "Eight setup blocks turn the inputs into a marker and a two-bit register. A will control both the next decrement and which digit reaches the receiver.","A · B · C");
    for(let j=0;j<=d;j++){
      const t=240+30*j,k=d-j,pos=1+12*k;
      const marker=sim.cell(t,pos),next=marker^Number(p.flip&&j===cut);
      const changed=!!p.flip&&j>cut;
      check(count(sim,t,pat12,d)===k);
      const transported=(3-b-2*c+j)%4,low=transported&1,high=transported>>1;
      if(!changed){
        check(sim.cell(t,pos+22)===low&&sim.cell(t,pos+(a?35:40))===high);
      }
      put(t,pos,changed?1:41,changed?[0]:[0,22,a?35:40],k,
        k?`${k} blocks and a marker`:"Choose the incoming digit",
        (changed?"The changed marker follows a different route. ":`The register holds ${high}${low}, or ${transported} in decimal. `)+
        (k?(p.flip&&j===cut?"The diagnostic flips this marker from one to zero. ":"")+
          `Over three ticks the count will ${next?"shrink by one.":"stay unchanged."}`:
          `The receiver takes the ${chooseHigh?"high":"low"} digit.`),changed?"Marker":"Marker · low · high");
      if(k){
        const remaining=count(sim,t+3,pat12,d);
        check(remaining===k-next);
        timing.push([t,`${k} blocks · bit ${next}`,`${remaining} at +3 ticks`]);
        if(j===cut){
          const r=put(t+3,1+12*remaining,1,[0],"−","Read the new count",
            `The register now follows ${remaining} complete blocks. The marker also determines which digit will reach site 2 at tick ${load}.`,"Blocks");
          r.value=String(remaining);
        }
      }else{
        result=chooseHigh?high:low;
        if(!changed)check(sim.cell(t,pos+35)===result);
      }
    }
  }else{
    put(0,15*d+2,2,[0,1],"AB","Two data cells",
      `The input bits sit just beyond ${d} repeated fifteen-cell blocks. Both the fast and slow paths use this layout.`,"A · B");
    check(sim.cell(27,15*d-7)===q);
    put(27,15*d-7,1,[0],"AND","A gate chooses the speed",
      `Rule 30 writes ${a} AND ${b} = ${q}. ${!auto&&p.flip?"A comparison flips this one bit. ":""}One selects the faster countdown. Zero selects a slower sequence of crossings.`,"AND");
    if(auto){
      const cutTime=63*d-11;
      comparison=canFlip?cutTime:first;
      let t=q?144:252,last=null;
      for(let k=d-4;k>=0;k--){
        const x=1+15*k;
        check(count(sim,t,pat15,d)===k);
        if(!k){
          if(t<first)put(t,1,1,[0],"0","No blocks remain",
            "The block count is zero. The two detector sites will read 01 shortly.","Marker");
          break;
        }
        const u=sim.cell(t,x),v=sim.cell(t,x+13),w=sim.cell(t,x+18);
        const change=p.flip&&t===edit[0];
        const f=v^Number(change),next=u^(f&(1-w));
        const delay=q?36:63+18*(next-u);
        if(!q){
          if(last!==null)check(last===u);
          last=next;
          check(sim.cell(t+delay,x-15)===next);
        }
        put(t,x,q?1:19,q?[0]:[0,13,18],k,
          q?"Fast crossing":`Wait ${delay} ticks`,
          q?`${k} blocks remain. The fast signal advances by one block every 36 ticks.`:
          (change?"After this sample the diagnostic flips A. ":"")+`Q = ${u}. The updated marker is ${u} XOR (${f} AND NOT ${w}) = ${next}. The next read is at tick ${t+delay}.`,
          q?"Marker":"Q · A · B");
        timing.push([t,`${k} left · ${q?"fast":u+" → "+next}`,`+${delay} ticks`]);
        t+=delay;
      }
      if(canFlip&&!p.flip)put(cutTime,0,2,[0,1],"Test","No report yet",
        "The diagnostic copy reports here. The ordinary signal takes eleven ticks longer to reach 01.","Detector");
    }else{
      result=q^Number(p.flip);
      for(const t of [144,252,36*d].filter((v,i,z)=>z.indexOf(v)===i)){
        const k=count(sim,t,pat15,d);
        if(t===36*d)check(result?k===0:k>=Math.floor((3*d-2)/7));
        const e=put(t,1+15*k,1,[0],k,`${k} complete blocks`,
          t===36*d?`The receiver starts now. ${k?"A positive count gives zero.":"No blocks remain, so it receives one."}`:
          "Count complete copies of the fifteen-cell word starting at site 1. The highlighted site lies just beyond the last block.","Blocks");
        e.value=String(k);
        timing.push([t,"Read the current count",k+" blocks"]);
      }
    }
  }
  if(!auto){
    for(let i=0;i<=ops.length;i++){
      const op=ops[i]??"?",t=load+100*i;
      check(sim.cell(t,2)===result);
      const label=op==="?"?"Test":op==="-"?"Clear":"NAND with "+op;
      put(t,2,1,[0],"K"+i,i?label:"Read the selected bit",
        `Site 2 holds ${result}. Next operation → ${label}. `+
        (op==="?"&&result?"The two alarm sites will report on the next tick.":"The evolving cells carry out the operation."),"Accumulator");
      if(op==="?"&&result){check(first===t+1);break;}
      result=op==="?"||op==="-"?0:1-(+op&result);
    }
  }
  if(first!==null)put(first,0,2,[0,1],"Hit","First report",
    "These two sites read 01 for the first time. The detector watched every intervening row.","Detector");
  else put(locked,1,13,[0],"Safe","The detector stays quiet",
    "The low thirteen cells have entered a closed set. No subsequent row can trigger the detector.","Site 1");
  return finish(sim,p,events,{edit,comparison,first,locked,timing,canFlip,load});
}
