// Sweep and its ternary interpretation share the same physical observer.
// The first zero seen in the moving scan gives an address. Only the
// measured XOR can authorize another stage. No address list is supplied.
import {row} from "./engine.mjs";
import {point,finish} from "./program-trace.mjs";
import {rayOrbit} from "./ray.mjs";
import {check} from "./readback.mjs";

const P=32;
function evolve(x,t){
  for(let i=0;i<t;i++)x^=x>>1n|x>>2n;
  return x;
}
function phase(n){
  let s=n+1;
  for(let p=32;n;p*=2,n>>=1)s+=((n+1)>>1)*p;
  return s;
}
function encode(n){
  // In the moving frame no bit to the left of −512 can affect this
  // strip. This is the exact right suffix of the compiled finite patch.
  const x=evolve(3n<<512n,P*phase(n)+1);
  return row([...x.toString(2).padStart(514,"0")].reverse().join(""),-512);
}
const taps=Array.from({length:9},(_,j)=>{
  const z=3n<<64n,delta=evolve(z,P<<j)^z;
  check(delta>0n);
  return 65-delta.toString(2).length;
});
function projection(n,trit){
  if(trit){
    let c=0,w=1;
    for(;n;n>>=1){
      const digit=[0,2,7].indexOf(n&7);
      check((n&7)!==5);
      if(digit>=0){c+=w*digit;w*=3;}
    }
    return Math.floor(c/3)+"/"+(2-c%3);
  }
  const g=n^(n>>1),v=[0,0];
  for(let j=0;g>>j;j++)v[j%2]|=((g>>j)&1)<<(j>>1);
  return v.join("/");
}
function scan(sim,t){
  for(let d=1;d<=taps.at(-1)-2;d++){
    const when=t+(d>>1),flag=sim.cell(when,when-2-d);
    if(flag!==Number(d%2===0)){
      const j=taps.indexOf(d+2);
      check(j>=0);
      return j;
    }
  }
  throw Error("No address in this strip.");
}
export function sweepReturn(p){
  const trit=p.mode==="tritloop";
  const inputs=trit?{"0/2":24,"2/2":56}:{"1/2":14,"5/6":46};
  if(!Object.hasOwn(inputs,p.word))throw Error(trit?"Enter 0/2 or 2/2.":"Enter 1/2 or 5/6.");
  let n=inputs[p.word];
  const edit=trit?[1056,1029]:[15904,15877],comparison=trit?12512:33312;
  const sim=rayOrbit(encode(n),145344,p.flip?new Map([edit]):undefined);
  const events=[],stages=[],paths=[];
  const put=(...args)=>events.push(point(sim,...args));
  const bit=(t,j)=>sim.cell(t,t-taps[j]);
  check(projection(n,trit)===p.word);
  put(0,0,2,[0,1],"In","Start from "+p.word,
    "The two cells at the right edge identify the common board. The finite strip to their left encodes the input. The observer starts its scan here.","Header");
  let t=0;
  commands:for(let round=0;round<(trit?2:4);round++){
    let offset=0;
    const path=[],reads=[];
    paths.push(path);
    for(;;){
      const start=t+offset;
      if(trit&&start===comparison){
        const d=bit(start,5);
        put(start,start-taps[5],1,[0],"Test","Read the new low register",
          p.flip?"The cell has changed after the edit. The diagnostic stops here without assigning new registers.":
          d?"One selects a decrement of Y. The scan stops at address 5.":"Zero carries the scan to address 6. X will increase and Y will reload.","Branch");
        if(p.flip)break commands;
      }
      const j=scan(sim,start),pulse=P<<j;
      const bias=Number(evolve(3n<<BigInt(taps[j+2]),2*pulse+1)&1n);
      const peer=start+(1+6*bias)*pulse,decision=peer+6*pulse;
      const a=1-bit(start+pulse,j+1),b=bit(peer,j+2),next=bit(decision,j+2);
      check((a^b)===next);
      path.push(j);
      const later=!trit&&round===3&&j===3;
      if(later)put(peer,peer-taps[j+2],1,[0],"Back","The first write returns",
        "The bit written at tick 15,904 supplies the second operand here. The first operand is one in both ordinary runs.","Returned bit");
      const note=p.flip&&decision===comparison?"The edited comparison ends here. We make no claim about decoded values after the edit.":
        next?"The XOR is one. The next scan starts farther along the record.":"The XOR is zero. This is the address that will be kept.";
      put(decision,decision-taps[j+2],1,[0],"A"+j,"Address "+j+" compares "+a+" and "+b,note,"XOR");
      reads.push([decision,"Address "+j+" · "+a+" ⊕ "+b+" = "+next]);
      if(p.flip&&decision===comparison)break commands;
      if(next){
        offset+=(33+16*j)*pulse;
        continue;
      }
      const mark=start+29*pulse,back=t+2*offset+P+32*pulse;
      if(!trit&&!round)put(mark,mark-taps[j+1],1,[0],"Save","Write the new record",
        p.flip?"The diagnostic changes this bit immediately after the sample.":"Remember this value. The fourth command reads it after two other commands.","Saved bit");
      if(p.flip&&!trit&&round>0){t=back;break;}
      const out=n^((2<<j)-1);
      check(P*(phase(out)-phase(n))===back-t);
      const answer=projection(out,trit);
      const flipHere=p.flip&&trit,changed=p.flip&&!trit;
      put(back,back-taps[5],1,[0],"R"+(round+1),changed?"Check the changed ray":"Return to "+answer,
        flipHere?"The diagnostic changes this cell after the return. The scan will read the same ray at tick 12,512.":
        changed?"The first return date is unchanged. We follow the raw observations after the edit.":
        trit&&!round?"Division by three has moved a ternary digit from X into Y. Compare the next operation.":
        "The displayed pair follows from the address measured on this orbit. A new command can start at this return.","Tap 5");
      stages.push({t,after:back,tag:trit?(!round?"Divide":j===5?"Y − 1":"Reload"):"Scan "+(round+1),reads,
        result:changed?"Tap "+bit(back,5):answer});
      t=back;n=out;
      break;
    }
  }
  return finish(sim,p,events,{span:86,center:t=>t-17,edit,comparison,sweepReturn:{trit,paths},
    schedule:[trit?"Transfer one ternary digit":"Where each scan ends",stages,
      p.flip?"Only returns through the edit have decoded values.":
      "Each tile lists the physical XOR decisions. The address at the first zero determines the new pair."]});
}
