// Construct a finite input patch before starting the Rule 30 orbit.
// Bits are ordered by increasing site, lowest binary place first.
import {row} from "./engine.mjs";
import {packedOrbit} from "./weighted-engine.mjs";
import {point,finish} from "./program-trace.mjs";
import {check} from "./readback.mjs";

const bits=(w,n)=>[...w.toString(2).padStart(n,"0")].reverse().join("");
const center=1024;
const table=Uint8Array.from({length:1024},(_,key)=>{
  let w=key&768;
  for(let bit=128;bit;bit>>=1)w|=(key^(w>>1|w>>2))&bit;
  return w&255;
});
function wind(data,width,ticks,guard=0n){
  let high=guard;
  for(let n=0;n<ticks;n++)high^=high>>1n|high>>2n;
  const size=BigInt(width),word=data|(high<<size);
  const hex=word.toString(16).padStart(2*Math.ceil((width+guard.toString(2).length)/8),"0");
  const bytes=Uint8Array.from(hex.match(/../g),byte=>parseInt(byte,16));
  for(let n=0;n<ticks;n++){
    let prev=0;
    for(let i=0;i<bytes.length;i++)prev=bytes[i]=table[((prev&3)<<8)|bytes[i]];
  }
  const result=BigInt("0x"+Array.from(bytes,b=>b.toString(16).padStart(2,"0")).join(""));
  check(result>>size===guard);
  return result&((1n<<size)-1n);
}

function compile(A,B,u,d,x){
  const delay=(A-1)/2-u,flight=981+2048*delay;
  const j=center+22+2048*u,lo=center-22-2048*d;
  const bottom=lo-17-11-flight;
  const width=j-11-flight-bottom;
  const right=1024*(B+2),total=right+6-bottom;
  const low=wind(0x202c2n,width,11,18281n+2n*BigInt(x));
  const gate=0x38301n+2n*BigInt(x);
  const register=wind(low,width,flight,gate);
  const header=BigInt((63<<17)|((B+1)%2<<2)|(A%2<<3));
  const target=register|(gate<<BigInt(width))|(header<<BigInt(total-23));
  const start=-1024*(A+1)+512;
  const seed=row("1"+"0".repeat(bottom-512-start-1)+bits(wind(target,total,512),total),start);
  const first=512+flight,second=first+33+2048*d;
  return {seed,j,first,second,right};
}

function parse(word){
  const [A,B,U,V]=word.split("/").map(Number);
  const ok=/^[135]\/[0-8]\/(1|2|5|6|9|10)\/[159]$/.test(word);
  const u=Math.floor((U-1)/4),d=(V-1)/4;
  if(!ok||B<A-1||B>A+3||u>(A-1)/2||d>u)
    throw Error("Try 3/2/6/5. A is 1, 3 or 5. B runs from A−1 to A+3. Choose U from 1, 2, 5, 6, 9, 10 up to 2A, and V from 1, 5, 9 up to U.");
  return {A,B,U,V,u,d,x:U-4*u-1};
}

export function balances(p){
  const {A,B,U,V,u,d,x}=parse(p.word);
  const {seed,j,first,second,right}=compile(A,B,u,d,x);
  const end=second+10,tie=A===B+1;
  const edit=[[first,j+6],[first+10,j],[first+10,j+1],[512,right-15]][p.state];
  const canFlip=p.state!==3||tie;
  if(p.flip&&!canFlip)throw Error("Choose B = A−1 to flip the incremented parity on a tie.");
  const sim=packedOrbit(seed,end,-200,right+200,p.flip?new Map([edit]):undefined);
  const events=[],put=(...args)=>events.push(point(sim,...args));
  const altered=k=>p.flip&&p.state===k;
  const meet=sim.cell(first-1,j+7),address=1^sim.cell(first,j+6)^Number(altered(0));
  const X=sim.cell(first+10,j),Y=sim.cell(first+10,j+1);
  const nextU=4*u+1+(X^Number(altered(1))),nextV=4*d+1-(Y^Number(altered(2)));
  const nor=sim.cell(first+11,j),equal=sim.cell(second-1,1025),answer=sim.read(end,1018,2);
  check(sim.cell(0,right-512-15)===B%2&&sim.cell(512,right-15)===(B+1)%2);
  check(meet===(Number(tie)^Number(altered(3)))&&sim.cell(first,j+6)===1-meet);
  check(sim.read(first,j-10,2)===String(x)+"0"&&X===(x^(1-address))&&Y===address);
  check(nor===1-((X^Number(altered(1)))|(Y^Number(altered(2)))));
  check(equal===Number(nextU===nextV)&&sim.cell(second,1024)===1-equal);
  check(answer===(equal?"11":"00"));
  for(let t=512;t<first-1;t++)check(sim.read(t,j+5,3)==="000");
  for(let t=first+11;t<second-1;t++)check(sim.read(t,1023,3)==="000");

  put(0,right-512-17,5,[3,2],"In","Two amounts before the increment",
    `A = ${A} and B = ${B}. The green cells show their parity. The distances of the two endpoints from zero carry the rest of each amount.`,"Parity A B");
  put(512,right-17,5,[3,2],"+1","B increases by one",
    `A stays at ${A}. B is now ${B+1}. `+(altered(3)?
      "The diagnostic flips only the newly written B parity after this tick.":"Watch the signals travel from opposite sides toward the first comparison."),"Parity A B");
  put(first-1,j+5,3,[0,1,2],"AB","The first signals arrive",
    `This is the first departure from 000 since tick 512. ${meet?"101 means a tie.":"100 means unequal."} The following tick turns this result into an address.`,"Contact");
  put(first,j-10,17,[0,1,16],"Pick","Which amount will change?",
    `U = ${U} and V = ${V}. The first two cells encode their low bits. The last cell is the control. `+
    (altered(0)?"After this reading the diagnostic reverses that control. ":"")+
    `The selected amount is ${address?"V":"U"}.`,"X Y control");
  put(first+10,j-1,4,[1,2],"UV","Read both new bits",
    `The two amounts after this write are ${4*u+1+X} and ${4*d+1-Y}. `+
    (altered(1)||altered(2)?"After sampling, the diagnostic flips the "+(altered(1)?"first":"second")+" bit.":"The untouched amount keeps its entire value."),"X′ Y′");
  put(first+11,j,1,[0],"NOR","Both writes feed a NOR",
    `The NOR is ${nor}. The complete updated amounts are U = ${nextU} and V = ${nextV}. The two lengths decide whether this bit arrives in time.`,"NOR");
  put(second-1,1023,3,[0,1,2],"Test","The second signals arrive",
    "All three sites stayed zero from the NOR through the preceding tick. Only a simultaneous arrival gives 101.","Contact");
  put(second,1024,1,[0],"Q","Compare the updated amounts",
    `Site 1,024 is active low. ${equal?"Zero means equal.":"One means unequal."} The comparison controls one final write.`,"Unequal");
  put(end,1017,4,[1,2],"Out","Two decisions, one final pair",
    `${equal?"Equality changes the right bit.":"Inequality changes the left bit."} The pair started at 10 and now reads ${answer}. Both comparisons happened on this run.`,"Final pair");
  const stages=[
    {t:0,after:512,tag:"Add 1",reads:[[0,`B = ${B}`]],result:B+1},
    {t:512,after:first-1,tag:"A = B?",reads:[[512,`${A} and ${B+1}`]],result:meet},
    {t:first,after:first+10,tag:"Write",reads:[[first,"Change "+(address?"V":"U")]],result:String(X)+Y},
    {t:first+11,after:second,tag:"U = V?",reads:[[first+11,`${nextU} and ${nextV}`]],result:equal},
    {t:second,after:end,tag:"Result",reads:[[second,"Write one bit"]],result:answer}
  ];
  return finish(sim,p,events,{span:84,edit,canFlip,comparison:end,
    balances:{A,B,U,V,nextU,nextV,address,equal,answer,first,second},
    schedule:["Compare, change and compare again",stages,
      "The comparison tiles show 1 for equal. The final tile shows the two physical bits in site order."]});
}

// The rightmost ten cells carry the parities and the address. At each
// sample the extreme ones have moved eight sites in opposite directions.
export function renew(p){
  const [U,V]=p.word.split("/").map(Number),u=(U-1)/128,d=(V-2)/128;
  if(!/^(1|129|257|385)\/(2|130|258|386)$/.test(p.word)||d>u)
    throw Error("Use 1, 129, 257 or 385 for U and 2, 130, 258 or 386 for V, with V at most U+1.");
  const R=22+2048*u,L=-54-2048*d,width=R-L-15;
  const high=0x213n+8n*BigInt(p.state);
  const low=wind(0x202c2n,width,9,high);
  const seed=row("100000"+bits(low,width)+bits(high,10),L);
  const edit=[7,R+1],end=41+2048*d;
  const sim=packedOrbit(seed,end,L-end-96,R+end+96,p.flip?new Map([edit]):undefined);
  const pair=[],events=[],put=(...args)=>events.push(point(sim,...args));
  const first=p.state^Number(p.flip);
  for(let t=0;t<end;t+=8){
    const l=L-t,r=R+t;
    check(sim.read(t,l-1,2)==="01"&&sim.read(t,r,2)==="10");
    const x=sim.cell(t,r-8),y=sim.cell(t,r-7),q=sim.cell(t,r-6);
    const a=Math.floor((r-6)/16),b=Math.floor((-l-22)/16);
    const v=[a+(x^(a&1)),b+(y^(b&1)),q];
    if(!t)check(v[0]===U&&v[1]===V&&q===p.state);
    else{
      const prev=pair.at(-1),choice=t===8?first:prev[2];
      check(v[0]===prev[0]+1-choice&&v[1]===prev[1]+choice&&q===1-choice);
    }
    check(sim.cell(t+1,r-8)===1-(x|y));
    pair.push(v);
  }
  const [a,b]=pair[1],tie=Number(a===b),answer=sim.read(end,-6,2);
  check(sim.cell(7,R+1)===p.state&&sim.cell(9,R)===1-((a&1)|(b&1)));
  for(let t=9;t<end-11;t++)check(sim.read(t,-1,3)==="000");
  check(sim.read(end-11,-1,3)==="10"+tie&&sim.cell(end-10,0)===1-tie&&answer===(tie?"11":"00"));

  put(0,R-9,10,[1,2,3],"In","Two amounts and one address",
    "The two ends of the row and these parity cells encode "+U+" and "+V+". The third green cell selects the first increment.","X Y address");
  put(7,R-2,10,[3],"Pick","Choose the first amount",
    (p.flip?"The diagnostic reverses this bit just after the sample. ":"")+"The next tick increases "+(first?"V":"U")+" by one.","Address");
  const read=(t,key,title,more)=>{
    const [x,y,q]=pair[t/8];
    put(t,R+t-9,10,[1,2,3],key,title,
      "U = "+x+" and V = "+y+". "+more+" The next increment goes to "+(q?"V":"U")+".","X Y address");
  };
  read(8,"+1","Only one amount changed","The following tick sends the result of NOR to the left.");
  put(9,R,1,[0],"NOR","Launch the comparison",
    "The signal crosses a gap whose length depends on U. A second signal approaches from the other side. Its distance depends on V.","NOR");
  read(16,"+2","The other amount increases","Both numbers have now increased by one.");
  read(24,"+3","Use the first address again","The comparison travels while the controller keeps working.");
  put(end-11,-1,3,[0,1,2],"Meet","The first arrival at the center",
    "The three cells have been zero since tick 9. The new pattern is "+(tie?"101 for equality.":"100 for inequality."),"Contact");
  put(end-10,0,1,[0],"Test","The comparison becomes a decision",
    "Site zero reports whether "+a+" differs from "+b+". A zero selects the second record, a one the first.","Unequal");
  read(end-1,"Now","Return to the running balances","The decision arrives with the original difference restored.");
  put(end,-7,4,[1,2],"Out","A separate pair receives the result",
    "The selected cell in the pair 10 toggles, giving "+answer+". The address above continues to alternate independently of this write.","Final pair");
  return finish(sim,p,events,{span:80,edit,comparison:end,renew:{pair,tie,answer}});
}

export function renewPanel(){
  return '<div class="row spread"><h3>Two balances every eight ticks</h3><span class="scan-status renew-count"></span></div>'+
    '<div class="duet-line renew-tiles">'+Array.from({length:6},()=>'<button data-pass><span></span><b>·</b><small></small></button>').join("")+'</div>'+
    '<small>Each tile decodes one row. Choose a tick to compare the two amounts. The address alternates while the comparison travels.</small>';
}
export function updateRenew(panel,s,t){
  const {pair}=s.renew,i=Math.floor(t/8),base=Math.max(0,i-5);
  panel.querySelector(".renew-count").textContent="U = "+pair[i][0]+" · V = "+pair[i][1];
  panel.querySelectorAll(".renew-tiles button").forEach((b,k)=>{
    const j=base+k;
    b.dataset.pass=8*j;
    b.setAttribute("aria-pressed",String(j===i));
    b.classList.toggle("read",j<=i);
    b.querySelector("span").textContent="t "+8*j;
    b.querySelector("b").textContent=j<=i?pair[j].slice(0,2).join(" / "):"·";
    b.querySelector("small").textContent=j>i?"":!j?"Start":pair[j][0]===pair[j-1][0]?"V + 1":"U + 1";
  });
}
