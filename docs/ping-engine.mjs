// Every bit in a turn comes from the stationary Rule 30 column.
// Ping.replay justifies reusing each recorded turn across different inputs.
export const period=149221, gap=793, maxBits=12;
export const ages=[3*period,2*period+gap,2*period,period+gap,gap,0];
export const targets=[1,1,1,1,0,0];
const need=(condition,msg)=>{if(!condition)throw new Error("Ping • "+msg)};

export function templates(spec){
  const bytes=atob(spec.reference), table=[];
  need(spec.period===period&&spec.site===-8720&&bytes.length===Math.ceil(period/8),"bad reference");
  for(const key of ["00","01","10","11"]){
    const bits=Uint8Array.from({length:period},(_,i)=>bytes.charCodeAt(i>>3)>>(i&7)&1);
    for(const i of spec.changes[key])bits[i]^=1;
    table.push(bits);
  }
  return table;
}

export function reconstruct(table,operands){
  const bits=new Uint8Array(period*operands.length);
  let state=0;
  for(let k=0;k<operands.length;k++){
    const turn=table[2*state+Number(operands[k])];
    bits.set(turn,period*k);
    state=1-turn[9228];
  }
  return bits;
}

// No code, turn number, source trace or timing input goes into this test.
export function scan(bits){
  const onsets=[], reports=[];
  for(let t=2*period;t<bits.length;t++){
    if(bits[t]||bits[t-gap])continue;
    const hit=bits[t-2*period]&&bits[t-period-gap];
    if(hit)onsets.push(t);
    if(hit||(t>=3*period&&bits[t-3*period]&&bits[t-2*period-gap]))reports.push(t);
  }
  return {onsets,reports};
}

// The independent 32-command source supplies explanations and assertions only.
const z=n=>"0".repeat(n);
const block=(a,b)=>String(a)+b+z(b?30:14);
const loop=a=>a+"1"+z(32)+a+z(17)+(1-a)+z(11);
const rules={0:block(0,1),1:block(0,0),2:loop(0),3:"01"+z(14),4:"10"+z(30),
  5:"001"+z(37),6:z(16),16:block(1,1),17:block(1,0),18:loop(1),26:loop(1).repeat(2),28:loop(0).repeat(2)};

export function source(code,turns){
  let tape=Array.from(code,b=>"000"+(1-b)+b+z(27)).join("")+"000001"+z(26)
    +Array.from(code,b=>z(6)+(1-b)+z(25)).join("");
  let i=0;
  const marks=[], pairs=[];
  function advance(){
    need(tape.length,"unexpected queue exhaustion");
    const slot=i%32;
    if(slot===25&&tape[0]==="1")marks.push(i);
    tape=tape.slice(1)+(tape[0]==="1"?rules[slot]??"":"");
    i++;
  }
  while(i<96*code.length+72)advance();
  for(let k=0;k<turns;k++){
    const a=Number(tape[0]), b=Number(tape[1]), lane=Math.max(0,k-code.length)%3;
    need(i%32===8+16*a+2*lane,"source pair misalignment");
    pairs.push({a,b,step:i+1,slot:(i+1)%32,size:tape.length-1+(a?(rules[i%32]?.length??0):0)});
    const stop=i+(k<code.length?(b?32:16):[34,18,12][lane]);
    while(i<stop)advance();
  }
  return {marks,pairs};
}

export function simulation(table,word){
  if(!/^[01]+$/.test(word)||word.length>maxBits)throw new RangeError("Enter 1 to 12 bits");
  const code=Array.from("0"+word,b=>"10"+b).join("");
  const operands=code+"100100";
  const bits=reconstruct(table,operands);
  const {onsets,reports}=scan(bits);
  const {pairs,marks}=source(code,operands.length);
  const end=bits.length-1;
  const visits=pairs.map((p,k)=>({...p,k,contact:k*period+8614+(p.a?1:3),tick:k*period+9228,
    generated:k>=code.length,marked:marks.includes(p.step)}));
  const hits=visits.filter(p=>p.marked);
  need(hits.length===marks.length && hits.length===reports.length &&
    hits.every((p,i)=>p.tick===reports[i]&&p.contact+613===p.tick),"source and column disagree");
  need(visits.every(p=>p.b===1-bits[p.tick-gap]&&(p.a^p.b)===bits[p.tick]),"wrong column");
  need(onsets.join()===reports.filter(t=>!reports.includes(t-period)).join(),"wrong onset");
  return {bits,onsets,reports,visits,marks,end,word,code,operands};
}
