import {row} from "./engine.mjs";
import {point,finish} from "./program-trace.mjs";
import {packedOrbit} from "./weighted-engine.mjs";
import {check} from "./readback.mjs";
import {dispatchSeed} from "./front_dispatch.mjs";

const head=0x994b659496525949652n;
const diamond=0x594b6594b6594b65949652594b6594b65949652d96525949652d9652d9652d96525949652594b65949652594b6594b659496525949652n;
const little=x=>[...x.toString(2)].reverse().join("");

export function borrow(p){
  const word=p.word;
  if(!/^[01]{1,16}$/.test(word))throw Error("Enter one to sixteen binary digits. Subtraction starts at the rightmost digit.");
  let input=head|(BigInt(p.state)<<73n);
  const bits=[...word].reverse().map(Number);
  for(const bit of bits)input=input<<436n|diamond|BigInt(1-bit)<<435n;
  const seed=row(little(input),-436*bits.length);
  // Edit the third high result when it still has a borrow. If the
  // borrow stops earlier use the first high result instead.
  const change=bits.length>=3&&!bits[0]&&!bits[1]?2:0;
  const edit=[change*288+48,-148*change+47];
  if(p.flip&&!p.state)throw Error("Select incoming borrow 1 for a comparison.");
  const sim=packedOrbit(seed,bits.length*288,-148*bits.length-650,650,p.flip?new Map([edit]):undefined);
  const events=[],digits=[];
  let result="",carry=p.state;
  const put=(...args)=>events.push(point(sim,...args));
  for(let k=0;k<bits.length;k++){
    const t=288*k,j=-148*k,bit=bits[k];
    // A site on a particular ray advances one place per tick.
    const old=sim.cell(t+47,j+46),v=sim.cell(t+48,j+47);
    const high=v^Number(p.flip&&k===change);
    const w=sim.cell(t+109,j+20),z=sim.cell(t+110,j+21),next=sim.cell(t+288,j-75);
    check(sim.cell(t,j+73)===carry&&sim.cell(t,j-1)===1-bit&&sim.cell(t,j-89)===0);
    check(old===bit&&v===(bit^carry)&&w===(carry&(1-high))&&z===1-w&&next===(carry&z));
    put(t,j+73,1,[0],"C"+k,k?"Borrow arrives":"Incoming borrow",
      `Digit ${k+1} of ${bits.length}, from the right. The incoming bit is ${carry}. At tick ${t+47} the digit and the borrow will be neighbors.`,"Borrow");
    put(t+47,j+46,2,[0,1],"D"+k,"Read the digit",
      `The digit is ${old}. XOR with the adjacent borrow ${carry} will write ${v} on the next row.`,"Digit · borrow");
    put(t+48,j+47,1,[0],"V"+k,"Write a digit",
      (p.flip&&k===change?"After this sample the comparison flips this result. ":"")+
      "The value on this ray controls a second write 88 positions away. The next borrow depends on that write.","Digit");
    put(t+109,j+20,1,[0],"W"+k,"Use the new digit",
      `A controlled flip has written ${carry} AND NOT ${high} into a cleared bit. The new value is ${w}.`,"Control");
    put(t+110,j+21,1,[0],"Z"+k,"Return the complement",
      `This site holds ${z}. Combined with the incoming borrow, it gives ${next} for the next digit.`,"Return");
    result=high+result;
    digits.push({t:t+48,old,carry,high,w,z,next,result});
    carry=next;
  }
  const t=sim.end;
  put(t,-148*bits.length+73,1,[0],"Out","Final borrow",
    `Reading the writes in reverse order gives ${result}. The outgoing borrow is ${carry}. ${p.flip?"This run contains one deliberate change.":"Each digit was read when it was written."}`,"Borrow");
  if(!p.flip)check(parseInt(result,2)+p.state===parseInt(word,2)+(carry<<bits.length));
  return finish(sim,p,events,{span:108,edit,canFlip:!!p.state,comparison:change*288+109,digits,result,carry});
}

export function options(p){
  if(!/^[0-3]{1,6}$/.test(p.word))throw Error("Enter one to six digits from 0 to 3. Each digit specifies two possible answers.");
  const length=p.word.length,seed=dispatchSeed(p.word,p.state);
  const edit=[1918,p.state?-322:-321];
  const sim=packedOrbit(seed,687+2340*length,-614*length-560,780,p.flip?new Map([edit]):undefined);
  const events=[],choices=[];
  const put=(...args)=>events.push(point(sim,...args));
  let addr=p.state;
  put(0,177,1,[0],"In","An address on one site",
    "Each digit of the program supplies two answers. Only the input cell at 177 sets the first address.","Address");
  for(let k=0;k<length;k++){
    const t=687+2340*k,x=-614*k,op=+p.word[k];
    const d=sim.cell(t,x-7),s=sim.cell(t,x+34);
    const u=sim.cell(t+1170,x-307),v=sim.cell(t+1170,x-273);
    const b=sim.cell(t+1231,x-321),g=sim.cell(t+1231,x-322);
    const ans=sim.cell(t+2340,x-580),next=(s?1-g:b)^Number(p.flip&&!k);
    check(d===(op&1)&&s===addr&&u===(s|(1-d))&&v===(s|d));
    check(sim.read(t+1230,x-322,3)==="00"+v&&b===v&&g===1-(op>>1));
    check(sim.cell(t+1231,x-312)===s&&ans===next);
    put(t,x-7,42,[41,0],"A"+k,k?"Answer becomes address":"First selection",
      `The address is ${s}. Command ${op} supplies data ${d}. A gate will write their OR into a cleared cell.`,"Address · data");
    put(t+1170,x-307,35,[0,34],"OR","Prepare the write",
      `Two sites now hold A OR NOT D and A OR D. Follow the second result, ${v}, to the new slot.`,"Pair");
    put(t+1230,x-322,3,[1,2],"0","Clear before writing",
      "The middle cell is zero. The cell on its right carries the result that will be copied into this slot.","Slot · result");
    put(t+1231,x-322,11,[1,0,10],"B"+k,"Choose the next answer",
      `Address ${s} selects ${s?"the complement of G":"the new B bit"}. ${p.flip&&!k?"This comparison flips just the selected site after the sample.":"Both alternatives are present on this row."}`,"B · G · A");
    choices.push({t:t+2340,op,s,d,b,g,ans});
    addr=ans;
  }
  put(sim.end,-614*length+34,1,[0],"Out","Address ready again",
    "The final answer can select another record. The proof allows an arbitrary continuation.","Address");
  return finish(sim,p,events,{span:120,edit,comparison:3027,choices});
}
