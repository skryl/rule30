// Binary program of DoubleRelayBobbinTrackShape. The payload in this
// hands-on replay is a short editable example. Compiled P can be enormous.
export const X=["10000000","01000000"],Y=["00100000","00010000"],Z="0000";
export const record=(word,pair=X)=>[...word].map(b=>pair[+b]).join("");
export const decodeX=tape=>tape.replace(/(10000000|01000000)/g,x=>x[1]);
export function trackTable(P){
  if(!/^[01]+$/.test(P))throw Error("Use a nonempty binary payload.");
  return [Y[0]+Z,Y[1]+Z,...X,Y[0]+Z,record(P,Y)+Z,"",""];
}

// Reconstruct every boundary independently of the command interpreter.
// The active half is the half at the *start* of each pair of sweeps.
export function trackRounds(P,run){
  let word=decodeX(run.word),half=0,k=0;
  const rounds=[];
  while(true){
    const {phase,data}=run.at(k);
    if(phase!==4*half||data!==record(word))throw Error("Unexpected position at the start of a round.");
    if(!word.length)break;
    const selected=[...word].filter((_,j)=>j%2===half).join("");
    const out=half?selected.replaceAll("1",P):selected;
    const mid=k+8*word.length;
    const stage=[...word].map(b=>(half&&b==="1"?record(P,Y):Y[+b])+Z).join("");
    const end=mid+stage.length;
    if(mid<=run.end&&run.at(mid).data!==stage)throw Error("Unexpected word after the first sweep.");
    rounds.push({k,word,half,selected,out,mid,end});
    if(end>run.end)break;
    k=end;
    half^=word.length%2;
    word=out;
  }
  return rounds;
}

// Only inspect the raw command stream through the current head. No
// padding at the end of a run, or on the left of the 21-slot window.
export function commandWindow(f,k){
  const last=Math.min(k,f.end-1),start=last-20;
  const bits=Array.from({length:21},(_,i)=>f.read(start+i));
  const taps=[0,10,20].map(i=>bits[i]);
  return {last,start,bits,taps,hit:taps.every(b=>b==="1")};
}

export function reports(f){
  const hits=[];
  for(let k=20;k<f.end;k++){
    if(f.read(k)==="1"&&f.read(k-10)==="1"&&f.read(k-20)==="1")hits.push(k);
  }
  return hits;
}

// TrackRetry.initial: sites 2…9 lie in the stationary part of the
// initial header in its moving frame, after one tick of preparation.
// Each 0,b,1 block of the first appendant is read low bit first.
// The queue store removes the initial 0, then prepends the guard.
export function retryCone(P){
  const digits="1"+[...trackTable(P)[0]].map(b=>"0"+b+"1").join("").slice(1);
  const step=row=>row.slice(0,-2).map((b,i)=>b^(row[i+1]|row[i+2]));
  const rows=[step([...digits.slice(2,12)].map(Number))];
  while(rows.length<3)rows.push(step(rows.at(-1)));
  return rows;
}

// The non-erasing Latch variant of Track, as in track_clock_repeat.py.
// A phase-zero singleton is a terminal *source* state, even though the
// tape keeps circulating. This example uses the small editable payload 010.
export function latchTable(P="010"){
  const rules=trackTable(P);
  rules[4]=Z+Y[0];
  rules[5]=record(P,Y)+rules[4];
  return rules;
}

// Reconstruct the external queue calendar from the heads returned by the
// tile reader. These are two different encodings. A tile tick is never
// passed off as a scheduled queue pulse on the screen.
const body=word=>[...word].reduceRight((a,b)=>8n*a+(b==="1"?6n:4n),0n);
export function clockGaps(run,from,count=60,read=true){
  const widths=run.rules.map(body);
  // Board(0, header).index is 4, so the period has four extra powers of two.
  const exponent=BigInt(4+8*Math.max(...widths.map(w=>(w>>1n).toString(2).length)));
  const gaps=[];
  let end=run.at(from).tail;
  for(let k=from;k<Math.min(from+count,run.end);k++){
    const high=run.read(k)==="1",i=k%8;
    const sub=(high?1n:3n)+(read?21n:0n);
    let gap=sub<<BigInt(3*k);
    if(high){
      gap+=widths[i]<<BigInt(3*end);
      end+=run.rules[i].length;
    }
    gaps.push(gap<<exponent);
  }
  return gaps;
}

// This function sees ONLY elapsed ticks. It has no access to queue contents,
// command indices, phase labels, or the program that generated the stream.
export function listen(gaps){
  let past=0;
  return gaps.map(ticks=>{
    const residue=Number(ticks%7n);
    const flag=[0,1,2,4].includes(residue);
    const hit=Boolean(flag&&(past&512)&&(past&524288));
    past=((past<<1)|Number(flag))&1048575;
    return {flag,hit,residue};
  });
}
