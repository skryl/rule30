import {tagReader} from "./moving-reader.mjs";

// The clock sees only the initial FIFO. Neither later tag states nor the
// expected result enter its update.
import {row,INPUTS} from "./engine.mjs";
import {record,trackTable,latchTable} from "./track-engine.mjs";
import {packedOrbit} from "./weighted-engine.mjs";

export const bobbin=["10000","00100","01000","0","00110"];
export const eight=["1000","00101000","01000001","000100010001","","","",""];
const [P,Y,X]=bobbin;
export const unary="10000000";
export const arithmetic=a=>["0100","0010",unary.repeat(a),unary,"","0001",unary.repeat(2),""];
const west="00111001101110011001010010000111100101111100111000100001011010110111100101101001000010000011111010001100010011101000111011110111110010001111000";
export const load=bits=>[...bits].map(b=>+b?Y:X).join("")+"0";
const pairBits=["00","01","10","11"];
const wheel="00011001000001100100010000001000011010000001000001000100000100100000010010000000110010000011010000000110001000100000100010000";
export function loopInput([a,b]){
  return wheel.slice(0,105)+(+a?Y:X)+wheel.slice(110,115)+(+b?Y:X)+wheel.slice(120);
}

// Exchange only records 11,12 and 14,15 on the 77-record source.
export function chain([x,y]){
  return load("00010001100"+(1-y)+y+"0"+(1-x)+x+
    "0000100010010101001100001100010001010000110000101000100001000");
}
export const encode=s=>[...s].map(c=>["1000","0100","0010","0001"]["ABCD".indexOf(c)]).join("");
// Three-sweep release of gate 8 (AND). Each digit is the position of a
// single high in a 5-bit packet. Only the first operand packet changes.
const release=a=>Array.from("3101111333313100001111333310"+a+"11200031011113333111131000011113333",
  d=>"0".repeat(+d)+"1"+"0".repeat(4-d)).join("");
export const examples=[
  ["x0","X0","Run to empty",X+"0","Follow the high written by phase 1. Its return at phase 3 leaves only zeros."],
  ["y0","Y0","Loop forever",Y+"0","At write position 1, every phase-2 high replaces itself. The queue never empties."],
  ["x","X","Remove the last zero",X,"X becomes Y, then Y becomes X. This live input exposes a false alarm in the physical receiver."],
  ["w","P⁸W","Drain after five passes",P.repeat(8)+"00001","Watch phase 4 write Z. Its extra high returns in phase 3, adding one zero and shifting later writes."],
  ["p","P⁸X","Keep recycling",P.repeat(8)+X,"Eight older P records circulate while X changes into Y and back again. Compare P⁸W."],
  ...pairBits.map(ab=>["nand"+ab,"NAND "+ab,"Test two inputs",load(ab),"Each input selects X or Y. The source empties exactly when NAND is true."]),
  ...pairBits.map(ab=>["xor"+ab,"XOR "+ab,"Run 77 records",chain(ab),"The queue writes both inputs, then their NAND. Only unequal inputs exhaust. Jump to the high commands below."]),
  ["release00","AND 00","Release after three sweeps",release(1),"Both operands flip on each sweep. At sweep 3 the stored pair is 11. AND is true and the queue empties at command 919."],
  ["release10","AND 10","Change one operand",release(2),"At sweep 3 the pair is 01. AND is false and this queue keeps circulating. The same tape and phase return ten commands apart."],
  ["track","Word substitution","Program rule 5",record("1111111"),"Change the bit string P in rule 5. The other seven rules stay fixed. A larger P can encode a two-counter program.",trackTable("1011")],
  ["latch","Repeating halt","Listen to pulse timing",record("00000"),"P = 010. Here a repeating pattern signals a halt while the queue keeps circulating. Input 00000 reaches that cycle at command 200. Compare the live loop 00100.",latchTable()],
  ["a2","AABD","Try eight phases",encode("AABD"),"Pairs of A shrink. BD becomes CA, which exposes an A on the next odd pass. The word empties at command 40.",eight],
  ["a4","AAAABD","Grow forever",encode("AAAABD"),"After two halvings, D reaches the front. DD generates one extra D each round.",eight],
  ["grow","Expansion","Three passes",unary.repeat(3),"Each round takes n to the next integer at or above 3n/2. The branch choices never settle into a loop.",arithmetic(3)],
  ["collatz","3n + 1","Accelerated Collatz",unary.repeat(7),"Even counts halve. Odd counts become (3n + 1)/2. Reaching one continues the program. The conjecture remains open.",arithmetic(1)],
  ["yyx","YYX0","Missed halt",load("110"),"Two leading Y records force a shield at tick 38. The source empties at command 54 and the clock misses it."],
  ["fivex","XXXXX Y0","Premature alarm",load("000001"),"Five X records force a signal at tick 105. This input repeats from command 63 and never empties."],
  ...INPUTS.map(ab=>["loop"+ab,"Loop "+ab,"Find all 16 gates",loopInput(ab),
    "Change just records 21 and 23 of a 25-record loop. With 00 the tape repeats every 170 commands. With 11 it drains after 15,195."])
];
export const letters=word=>word.replace(/1000|0100|0010|0001/g,s=>"ABCD"[s.indexOf("1")]);
export const example=id=>examples.find(([k])=>k===id);
export const meanings=["P","Y","X","0","Z"];
export const seenAt={
  x0:[[0,"Start"],[1,"Write Y"],[2,"Child"],[8,"Read child"],[9,"Only zeros"],[12,"Empty"]],
  y0:[[0,"Start"],[2,"Write X"],[7,"Read child"],[12,"Read again"]],
  x:[[0,"X"],[5,"Y"],[10,"X again"]],
  w:[[44,"Write Z"],[45,"Pass 1"],[88,"Shift"],[90,"2"],[135,"3"],[180,"4"],[225,"5"],[230,"Empty"]],
  p:[[41,"Write Y"],[45,"Pass 1"],[87,"Write X"],[90,"Pass 2"]],
  a2:[[8,"BDA"],[16,"ACA"],[24,"AA"],[32,"A"],[40,"Empty"]],
  a4:[[24,"AACA"],[40,"ABD"],[56,"DDD"],[80,"6 Ds"]]
};
const gates=[[1035,1175,1286],[1035,1176,1256,1918],[1031,1195,1366,1974],[1031,1196,1360]];
for(const ab of ["00","10"])seenAt["release"+ab]=[
  [0,"Start"],[320,"Sweep 1"],[560,"Sweep 2"],[700,"Release"],[722,"Operand A"],[732,"Operand B"],
  ...(ab==="00"?[[919,"Empty"]]:[[1161,"Loop"],[1171,"Repeat"]])
];
seenAt.yyx=[[0,"Input"],[53,"Final zero"],[54,"Empty"]];
seenAt.fivex=[[0,"Input"],[63,"Repeat"],[68,"Same tape"]];
pairBits.forEach((ab,i)=>{seenAt["xor"+ab]=gates[i].map((n,k)=>[n,["Write x","Write y","Write NAND","Empty"][k]]);});

export function positions(q,word,m){
  return [...word].flatMap((b,j)=>+b?[(q+j)%m]:[]);
}

// Permanent slot numbers give exact undo without rerunning the source.
export function source(word,rules=bobbin,limit=4096){
  if(!/^[01]{0,512}$/.test(word))throw Error("Use up to 512 binary digits.");
  const reader=tagReader(word,rules);
  let stream=reader.initial,cycle=null;
  const m=rules.length,ends=[word.length],ones=[],parents=[],first=new Map();
  for(let i=0;i<word.length;i++)if(+word[i])ones.push(i);
  for(let k=0;k<limit&&k<stream.length;k++){
    if(!cycle&&stream.length-k<=160){
      const key=k%m+"."+stream.slice(k);
      if(first.has(key))cycle=[first.get(key),k];
      else first.set(key,k);
    }
    const {head,output}=reader.advance(k);
    if(head!==stream[k]||output!==(head==="1"?rules[k%m]:""))throw Error("Moving tag read disagrees with the source.");
    if(head==="1"){
      for(let j=0;j<output.length;j++){
        parents[stream.length+j]=k;
        if(+output[j])ones.push(stream.length+j);
      }
      stream+=output;
    }
    ends.push(stream.length);
  }
  const end=ends.length-1,halted=end===stream.length;
  function at(k){
    if(!Number.isInteger(k)||k<0||k>end)throw RangeError("Command outside this replay.");
    const tail=ends[k],phase=k%m,q=tail%m,head=k===tail?"":stream[k];
    const data=stream.slice(k,tail),append=head==="1"?rules[phase]:"";
    const active=ones.filter(i=>i>=k&&i<tail);
    return {k,phase,q,head,data,tail,append,parent:k<tail?parents[k]:undefined,active,
      residues:active.map(i=>i%m),newHighs:positions(q,append,m),next:(q+append.length)%m};
  }
  return {at,end,cycle,halted,word,rules,reader,read:k=>k>=0&&k<end?stream[k]:""};
}

// Run one copy per input. Infer each truth table from four raw queue heads.
export function loopLogic(){
  const runs=INPUTS.map(ab=>source(loopInput(ab),bobbin,16000));
  const heads=k=>runs.map(r=>r.read(k)).join("");
  const opcode=k=>parseInt([...heads(k)].reverse().join(""),2);
  const first=[];
  for(let k=340;k<=773;k++)first[opcode(k)]??=k;
  return {runs,first,heads,opcode};
}

// Raw Flare.Bobbin.board, west at phase 47 and the entrance at site 9.
// The position list is least significant digit first in base eight.
export function install(word,n=0){
  if(!/^[01]{0,512}$/.test(word)||!Number.isInteger(n)||n<0||n>32)throw Error("Use up to 512 bits and a nonnegative station distance of at most 32.");
  const q=word.length%5,digits=positions(0,word,5);
  let z=BigInt(digits.length?[5,1,2,3,6][q]:[16,4,0,8,12][q]);
  digits.forEach((r,i)=>{z+=BigInt([5,3,2,1,4][r])<<BigInt(3*i+3);});
  const swap=((z>>3n)&7n)|((z&7n)<<3n)|(z&~63n);
  const fuel=0xfad99e78n|((0xebn^swap)<<32n);
  return row([...fuel.toString(2)].reverse().join(""),9+13*n,west);
}
// The five templates encode tape length modulo five. Each 1 sets a pin
// indexed by its position modulo five in an independent bank. These are
// the input layouts of FlareBobbinTwoLayout. No verdict is stored here.
const support=[
  (1n<<84n)|0x107ad99e78n,0x98c80026fad99e78n,(1n<<86n)|0x107ad99e78n,
  (1n<<87n)|0x873ad99e78n,(1n<<88n)|0x107ad99e78n
];
const bank=[
  [[48,44,49,39,38],[39,40,48,38,36],[50,40,37,42,43],[41,38,43,45,44],[48,40,41,37,43]],
  [[40,41,43,37,42],[43,47,50,44,35],[51,44,45,48,41],[42,36,31,48,40],[44,50,51,45,49]]
];
export function limitedSeed(word){
  if(!/^[01]{0,512}$/.test(word))throw Error("Use up to 512 binary digits.");
  const q=word.length%5,ones=positions(0,word,5);
  if(ones.length>2)throw Error("This fixed detector supports at most two ones.");
  let patch=support[q];
  ones.forEach((position,i)=>{patch|=1n<<BigInt(bank[i][q][position]);});
  return row([...patch.toString(2)].reverse().join(""),9,west);
}
export function receiver(word,n=0,limited=false){
  const seed=limited?limitedSeed(word):install(word,n),a=seed.start;
  const sim=packedOrbit(seed,1400+26*n,-600,Math.max(980,a+43),undefined,2);
  const packets=[];
  let alarm=null,spatial=null;
  for(let t=0;t<=sim.end;t++){
    if(t>=29&&sim.read(t,a+21,6)==="111101"&&t<sim.end)packets.push(t+1);
    if(t&&!sim.trace[t]&&!sim.trace[t-1]&&alarm===null)alarm=t;
    if(spatial===null&&sim.read(t,-2,4)==="0011")spatial=t;
  }
  return {sim,packets,alarm,spatial,seed};
}
