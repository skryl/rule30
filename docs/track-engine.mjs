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
    if(phase!==4*half||data!==record(word))throw Error("Track boundary mismatch.");
    if(!word.length)break;
    const selected=[...word].filter((_,j)=>j%2===half).join("");
    const out=half?selected.replaceAll("1",P):selected;
    const mid=k+8*word.length;
    const stage=[...word].map(b=>(half&&b==="1"?record(P,Y):Y[+b])+Z).join("");
    const end=mid+stage.length;
    if(mid<=run.end&&run.at(mid).data!==stage)throw Error("Track write mismatch.");
    rounds.push({k,word,half,selected,out,mid,end});
    if(end>run.end)break;
    k=end;
    half^=word.length%2;
    word=out;
  }
  return rounds;
}
