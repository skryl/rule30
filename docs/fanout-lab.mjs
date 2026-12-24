// Ray j at tick t is physical site j-t. Every update of the prefix
// through ray 1954 is independent of the cells beyond that prefix.
export const outlets=Object.freeze([
  82,177,231,237,245,277,282,290,297,308,419,476,506,562,570,610,876,977,
  1103,1132,1161,1179,1200,1216,1273,1309,1314,1329,1350,1389,1407,1459,
  1470,1485,1491,1513,1561,1589,1640,1647,1686,1749,1860,1954
]);
export const fanFirst=2706, fanLast=2738;
export const logicOutlets=Object.freeze([93,105,130,134,150,162,177,188,226,294,303,335,370]);
export const logicFirst=3384,logicLast=3400;
const cache=new Map();

function history(seed,sites,first,last){
  if(cache.has(seed))return cache.get(seed);
  const mask=(1n<<BigInt(sites.at(-1)+1))-1n;
  let row=seed;
  const saved=[];
  for(let t=0;t<=last+1;t++){
    if(t>=first)saved.push(row);
    row=((row<<2n)^((row<<1n)|row))&mask;
  }
  cache.set(seed,saved);
  return saved;
}

function sample(seed,sites,first,last,t){
  if(!Number.isInteger(t)||t<first||t>last)throw new RangeError("Choose an available tick");
  const log=history(seed,sites,first,last),r=log[t-first],next=log[t-first+1];
  const bit=(row,j)=>Number((row>>BigInt(j))&1n);
  const gates=sites.map(j=>({
    ray:j,site:j-t-1,triple:[bit(r,j-2),bit(r,j-1),bit(r,j)].join(""),
    value:bit(next,j)
  }));
  return {gates,ones:gates.reduce((sum,g)=>sum+g.value,0)};
}

function binary(b){
  if(b!==0&&b!==1)throw new RangeError("Choose a binary input");
  return BigInt(b);
}

export function fanoutStep(b,t){
  return sample(19n|(binary(b)<<8n),outlets,fanFirst,fanLast,t);
}

export function logicStep(a,b,t){
  return sample(11n|(binary(a)<<5n)|(binary(b)<<6n),logicOutlets,logicFirst,logicLast,t);
}

const fanNotes="https://github.com/skryl/rule30/blob/main/research/bobbin/logic_return/PrimeSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlow";
const initialFan={logic:0,a:0,b:0,turn:0,receiver:0};
const chooseFan=(field,key,label,active)=>'<button type="button" data-fan-'+field+'="'+key+'" aria-pressed="'+active+'">'+label+'</button>';
const shiftFan=(amount,label,disabled)=>'<button type="button" data-fan-step="'+amount+'"'+(disabled?' disabled':'')+'>'+label+'</button>';

// Rows correspond to actual output ticks, columns to ordered receiver
// addresses. The gap between two columns does not measure distance.
function fanMap(steps,first,turn,receiver){
  const count=steps[0].gates.length;
  const cell=352/count,pitch=198/steps.length;
  const x=50+receiver*cell,y=6+turn*pitch;
  const paths=["",""];
  steps.forEach(({gates},row)=>gates.forEach((gate,col)=>{
    paths[gate.value]+="M"+(50+cell*col+.5).toFixed(2)+" "+(6+pitch*row+.5).toFixed(2)+
      "h"+(cell-1).toFixed(2)+"v"+(pitch-1).toFixed(2)+"h-"+(cell-1).toFixed(2)+"Z";
  }));
  let labels="";
  for(let i=0;i<steps.length;i+=(steps.length-1)/4){
    labels+='<text x="41" y="'+(6+pitch*(i+.5)+4.5)+'" text-anchor="end" fill="'+(i===turn?"#ffc579":"#9eafbf")+'">'+(first+i+1)+'</text>';
  }
  return '<svg class="fan-map" data-fan-map viewBox="0 0 406 213" role="img" aria-label="Output history, '+count+' receivers from left to right. Output ticks '+(first+1)+' to '+(first+steps.length)+' run down the page.">'+
    '<path fill="#263a49" d="'+paths[0]+'"/><path fill="#55c7be" d="'+paths[1]+'"/>'+labels+
    '<rect x="49" y="'+(y-.6)+'" width="354" height="'+(pitch+1.2)+'" rx="1.4" fill="none" stroke="#ffc579" stroke-width="1.4"/>'+
    '<rect x="'+(x+.3)+'" y="'+(y+.3)+'" width="'+(cell-.6)+'" height="'+(pitch-.6)+'" fill="#ffc579"/>'+
    '<path d="M'+(x+cell/2)+' 5l-3.8 -5h7.6Z M'+(x+cell/2)+' 205l-3.8 5h7.6Z" fill="#ffc579"/>'+
    '<rect x="50" y="6" width="352" height="198" fill="transparent" class="fan-pick"/></svg>';
}

export function fanoutExample(state=initialFan){
  const {logic,a,b,turn,receiver}=state;
  const first=logic?logicFirst:fanFirst,last=logic?logicLast:fanLast,t=first+turn;
  const steps=Array.from({length:last-first+1},(_,i)=>logic?logicStep(a,b,first+i):fanoutStep(b,first+i));
  const {gates,ones}=steps[turn],{site,ray,triple,value}=gates[receiver];
  const n=gates.length,period=logic?8:16,signal=logic?(1-a)&b:b;
  const row=logic?"11010"+a+b:"11001000"+b;
  const seed=[...row].map((u,i)=>{
    const label=i===row.length-1?"B":logic&&i===5?"A":"";
    return '<span class="'+(u==="1"?"lit ":"")+(label?"fan-pin":"")+'">'+u+'<small>'+(label||i)+'</small></span>';
  }).join("");
  const note=turn%period===0?(logic?"All 13 receivers write the gate result.":"All 44 receivers write the complement of B."):
    logic&&turn%period===4?"All 13 receivers now write the opposite result.":
    "These are the intervening updates. Each receiver continues to follow Rule 30.";
  const jumps=[[0,"First"],[3,"Between"],[period,"Repeat"],[2*period,"Again"]];
  const options=gates.map((g,i)=>'<option value="'+i+'"'+(i===receiver?' selected':'')+'>#'+(i+1)+' · Ray '+g.ray+'</option>').join("");
  const bit=d=>'<span class="bank-cell'+(+d?" high":"")+'">'+d+'</span>';
  return '<div class="lab-copy"><p><strong>How many places can one bit reach?</strong> Change a starting bit and watch all the receivers on the same tick. Every cell outside the seed starts at zero.</p>'+
    '<div class="lab-choices bank-choices">'+chooseFan("mode",0,"One input · 44 copies",!logic)+chooseFan("mode",1,"Two inputs · 13 copies",!!logic)+'</div>'+
    '<div class="fan-seed"><div class="lab-key">Starting cells <span>Tick 0</span></div><div class="lab-bits">'+seed+'</div>'+
    '<div class="lab-choices">'+(logic?chooseFan("bit","a","A = "+a,!!a):"")+chooseFan("bit","b","B = "+b,!!b)+'<span>Flip a bit to rerun</span></div></div>'+
    '<p>'+(logic?'The row computes <b>(NOT A) AND B = '+signal+'</b>. The receivers write this result at tick 3385, then its complement four ticks later.':'At tick 2706 the neighbors at every receiver read <b>B, B, 1</b>. Each center becomes NOT B on the next tick. The same update repeats every 16 ticks.')+'</p>'+
    '<p>Each receiver moves one site west per tick. Lean proves that either seed supports arbitrarily many simultaneous copies, allowing other positions, times and a common inversion.</p>'+
    '<div class="lab-links"><a href="'+fanNotes+(logic?"Logic":"Fanout")+'.md">Proof and seed →</a></div></div>'+
    '<div class="lab-graphic"><div class="lab-key">'+n+' receivers · output ticks ↓ <span class="fan-ones">'+ones+' of '+n+' high</span></div>'+
    fanMap(steps,first,turn,receiver)+
    '<div class="lab-key fan-key"><b>1 · High</b><b>0 · Low</b><span>Selected cell</span></div>'+
    '<div class="strike-step bank-step">'+shiftFan(-1,"Back",t===first)+'<strong class="fan-tick">Tick '+t+' → '+(t+1)+'</strong>'+shiftFan(1,"Next",t===last)+'</div>'+
    '<div class="lab-choices bank-jumps">'+jumps.map(([i,s])=>chooseFan("jump",i,s,i===turn)).join("")+'</div>'+
    '<label class="fan-choose">Receiver <select data-fan-receiver>'+options+'</select></label>'+
    '<div class="fan-site" aria-live="polite"><span>Site '+site+'</span>'+[...triple].map(bit).join("")+'<span>→</span>'+bit(value)+'</div>'+
    '<p class="bank-note">'+note+' Select a cell in the diagram to see its three inputs. Columns follow receiver order, with gaps removed.</p></div>';
}

export function attachFanout(panel){
  const state={...initialFan};
  function draw(selector){
    panel.innerHTML=fanoutExample(state);
    const control=panel.querySelector(selector);
    (control?.disabled?panel.querySelector("[data-fan-step]:enabled"):control)?.focus({preventScroll:true});
  }
  panel.onchange=e=>{
    if(!e.target.matches("[data-fan-receiver]"))return;
    state.receiver=+e.target.value;
    draw("[data-fan-receiver]");
  };
  panel.onclick=e=>{
    if(e.target.closest(".fan-pick")){
      const surface=e.target.closest("svg");
      const p=new DOMPoint(e.clientX,e.clientY).matrixTransform(surface.getScreenCTM().inverse());
      const cols=state.logic?13:44,rows=state.logic?17:33;
      state.receiver=Math.min(cols-1,Math.max(0,Math.floor((p.x-50)*cols/352)));
      state.turn=Math.min(rows-1,Math.max(0,Math.floor((p.y-6)*rows/198)));
      draw("[data-fan-receiver]");
      return;
    }
    const target=e.target.closest("button");
    if(!target)return;
    const d=target.dataset;
    if(d.fanMode!==undefined){
      state.logic=+d.fanMode;state.turn=state.receiver=0;
    }else if(d.fanBit==="a"||d.fanBit==="b")state[d.fanBit]^=1;
    else if(d.fanStep)state.turn+=+d.fanStep;
    else if(d.fanJump!==undefined)state.turn=+d.fanJump;
    else return;
    const key=target.getAttributeNames().find(name=>name.startsWith("data-fan-"));
    draw("["+key+'="'+target.getAttribute(key)+'"]');
  };
}
