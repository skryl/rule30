import {GATES,row} from "./engine.mjs";
import {point,finish} from "./program-trace.mjs";
import {packedOrbit} from "./weighted-engine.mjs";
import {compile,cost,detector,program} from "./commands.mjs";
import {gate,check} from "./readback.mjs";
import {loadLayout} from "./counted.mjs";
import {quarter} from "./transfer-data.mjs";
import {final} from "./controller-data.mjs";

const little=x=>[...x.toString(2)].reverse().join("");
const block="000100111110";
const pack=(n,x)=>BigInt("0b"+x.toString(2)+"011111001000".repeat(n));
const format=(d,r,g,ops)=>d+"/"+r+"/"+g+ops;

export function distance(p){
  const f=p.word.match(/^([1-9]|[12][0-9]|3[0-2])\/([0-9A-F]{1,8})$/);
  if(!f||!(parseInt(f[2],16)&1))throw Error("Enter a count 1–32 and an odd hexadecimal payload, for example 12/9B.");
  const d=+f[1],payload=parseInt(f[2],16),t=30*d;
  const seed=row("0"+block.repeat(d)+little(payload),0,"111110010000");
  const sim=packedOrbit(seed,t,-550,12*d+560),events=[];
  for(let u=0;u<t;u++)check(sim.read(u,0,2)!=="01");
  for(let n=d;n>0;n--){
    const u=30*(d-n),x=1+12*n;
    check(sim.read(u,1,12*n)===block.repeat(n)&&sim.cell(u,x)===1);
    events.push(point(sim,u,x-12,13,[12],n,n+" blocks left",
      `The last block ends just before site ${x}. The payload always starts with a one. Thirty more ticks move this boundary twelve sites left.`,"Boundary"));
  }
  check(sim.read(t,0,2)==="01");
  events.push(point(sim,t,0,2,[0,1],"Hit","First report",
    "The final block has disappeared. The payload reaches site 1 and the stationary detector reads 01 for the first time.","Alarm"));
  return finish(sim,p,events,{depth:d,comparison:t});
}

const words=[0x90e24073757,0x140c57c353f,0xb5450073757,0x1045997c353f];
const address=[7,24,9,26];
const number=s=>parseInt([...s].reverse().join(""),2);

export function crossing(p){
  const add=p.mode==="quarter",f=p.word.match(/^([0-9]|1[0-9]|2[0-4])\/([0-9]|1[0-9]|2[0-4])\/([0-9A-F])(?:\/([01?-]{1,8}))?$/);
  if(!f)throw Error("Try 8/8/6 or 8/8/6/1?0-1?. Each count can be 0–24. The program accepts up to eight 0, 1, ? or − commands.");
  const [,rd,lr,code,ops=""]=f,d=+rd,r=+lr,g=parseInt(code,16),a=p.state>>1,b=p.state&1;
  const offset=add?4:2,start=30*offset,load=30*r+(add?184:90),op=GATES[g].name;
  const payload=add?0x1e71d966af4341d5n|BigInt(a)<<1n|BigInt(b)<<18n:BigInt(loadLayout[g]|a<<8|b<<9);
  const x=pack(d+offset,payload);
  const commands=Array(10*(r+offset)-1).fill(2).concat(add?[3,...quarter[g]]:[3,0,0,4,3,5,3,3,3],program(ops),final);
  const limit=cost(commands),seed=compile(commands,x,limit+600,"");
  const value=j=>add?((1-a)+2*Number(a===b)+j)%4:gate(g,a,b)^(j&1);
  const canFlip=r===d&&d>=(add?5:1),cut=Math.min(add?2:3,d-(add?5:1));
  if(p.flip&&!canFlip)throw Error("A diagnostic needs equal counts and "+(add?"at least five blocks.":"a positive count."));
  const edit=canFlip?[start+30*cut,1+12*(d-cut)+(add?address[value(cut)]:3)]:undefined;
  const sim=packedOrbit(seed,limit,-550,940,p.flip?new Map([edit]):undefined);
  const {first,locked}=detector(sim,limit),end=first??locked,events=[],moves=[];
  const put=(...args)=>events.push(point(sim,...args));
  const base=1+12*(d+offset);
  put(0,base+(add?1:8),add?18:2,[0,add?17:1],"AB","Start the countdown",
    `${offset} setup blocks precede ${d} data blocks. The left program has room for ${r}. The input bits are the only two highlighted cells.`,"A · B");
  check(events[0].value===""+a+b);
  if(!add)put(30,1+12*(d+1)+6,2,[0,1],"OR","Two cells carry the gate",
    "The OR of these neighboring sites gives the selected truth-table entry. The next crossing puts it into one cell.","OR inputs");
  for(let j=0;j<=Math.min(d,r);j++){
    const n=d-j,t=start+30*j,k=1+12*n;
    if(t===end)break;
    check(sim.read(t,1,12*n)===block.repeat(n));
    const intervening=add&&p.flip&&j>cut&&j<cut+5;
    const val=value(j)^(p.flip&&j>cut?(add?2:1):0);
    const detail=p.flip&&j===cut?` The comparison changes site ${edit[1]} after this reading.`:"";
    if(intervening){
      put(t,k,29,[],"·","The change is spreading","Five transfers restore a standard register. These sites show the unclassified intermediate word.","In transit");
      continue;
    }
    if(add){
      check(number(sim.read(t,k,45))===words[val]);
      put(t,k+3,26,[25,0],j,j?"Add one, keep two bits":"Load a two-bit register",
        (j?`The low bit toggles. When it was one, the carry toggles the high bit too. The new value is ${val}.`:
        "The high digit is equality of A and B. The low digit is NOT A. The register reads "+val+".")+detail,"High · low");
    }else{
      check(number(sim.read(t,k,13))===[5975,5439][val]);
      put(t,k,13,[3],j,j?"Pass one block":op+" reaches a single cell",
        (j?`The bit changes polarity at each crossing. ${n} blocks remain between it and the receiver.`:
          `The first two crossings computed ${op} from the physical inputs. Site ${k+3} holds the answer.`)+detail,"Bit");
    }
    moves.push({t,n,k,val});
  }

  let q=add?(g>>(value(d)^(p.flip?2:0)))&1:value(d)^Number(p.flip);
  if(d!==r)check(first===start+30*Math.min(d,r)+Number(r<d));
  else for(let i=0;i<=ops.length;i++){
    const c=ops[i]??"?",t=load+100*i;
    check(sim.cell(t,2)===q);
    const task=c==="?"?(q?"Test finds a one":"Test finds zero"):c==="-"?"Clear":"NAND with "+c;
    put(t,2,1,[0],i?"K"+i:"K",i?task:"Load the accumulator",
      (i?"":(add?`The ${op} command used both register bits. `:"The receiver took the carried bit. "))+task+
      (c==="?"&&q?". The detector will report on the next tick.":i===ops.length?". The final test fails.":". The next value arrives 100 ticks later."),"K");
    if(c==="?"&&q){check(first===t+1);break;}
    q=c==="?"||c==="-"?0:1-(q&+c);
  }
  if(first!==null)put(end,0,2,[0,1],"Hit","First report",
    d<r?"The payload arrived before the left program was ready. The detector reads 01 at the block boundary.":
    d>r?"The program reached its release before the data. The detector reads 01 one tick after release.":
    "The test succeeded. This is the first 01 at sites 0 and 1.","Alarm");
  else put(end,1,13,[0],"Safe","Silent forever",
    "The low thirteen cells now belong to a closed set. Every continuation stays silent.","Site 1");
  const suffix=ops?"/"+ops:"";
  return finish(sim,p,events,{edit,first,locked,moves,canFlip,comparison:d===r?load:end,
    lengths:{d,r,start,g:code,suffix,load,alternatives:[d-1,d,d+1].filter(z=>z>=0&&z<=24).map(z=>
      [format(d,z,code,suffix),z===d?load:start+30*Math.min(d,z)+Number(z<d),z])}});
}
