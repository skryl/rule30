// Integer sites run left to right. Periods are indexed outwards from the patch.
export const CARRIER = "0111111001001101101000110000";
export const PRINT = "69693CA0 2185B72D 8F2E14B8 672847B1 86A2C6C8 6CADB85E 2674B6C8".replaceAll(" ", "");
export const LOAD = ["00222", "00012"];
export const GATES = [
  ["Zero", "0", "120122", "Write zero, whatever the input."],
  ["NOR", "¬(A ∨ B)", "000122", "Write one only when both inputs are zero."],
  ["A and not B", "A ∧ ¬B", "0120122", "Pass A through only when B is zero."],
  ["Not B", "¬B", "22", "Flip B and keep A unchanged."],
  ["Not A and B", "¬A ∧ B", "22000122", "Pass B through only when A is zero."],
  ["Not A", "¬A", "0101122", "Write the opposite of A into B."],
  ["XOR", "A ⊕ B", "2", "Write one when the two inputs differ. Flip A as well."],
  ["NAND", "¬(A ∧ B)", "0332222", "Write zero only when both inputs are one."],
  ["AND", "A ∧ B", "2000122", "Write one only when both inputs are one."],
  ["XNOR", "¬(A ⊕ B)", "222", "Write one when the two inputs match. Flip A as well."],
  ["Copy A", "A", "0131222", "Transfer the old value of A to B."],
  ["B implies A", "B → A", "20332222", "Write zero only when B is one and A is zero."],
  ["Keep B", "B", "2222", "Keep both bits. Four ticks pass before the code returns."],
  ["A implies B", "A → B", "012222", "Write zero only when A is one and B is zero."],
  ["OR", "A ∨ B", "0003322", "Write one if either input is one."],
  ["One", "1", "12222", "Write one, whatever the input."],
].map(([name, formula, pulses, description], i) => ({
  name, formula, pulses, description, hex: i.toString(16).toUpperCase(),
  aux: [3,12].includes(i) ? "A" : [6,9].includes(i) ? "¬A" : "0",
}));

export function row(data, start = 0, left = "0", right = "0") {
  return {data, start, left, right};
}
export function get(seed, site) {
  const j = site - seed.start;
  if (j < 0) return +seed.left[(-1 - j) % seed.left.length];
  if (j < seed.data.length) return +seed.data[j];
  return +seed.right[(j - seed.data.length) % seed.right.length];
}

// Store the whole dependency cone, dropping the two unsupported edges each
// tick. For a diagnostic copy only, pass a fixed map of after-sample flips.
// No register operation or UI callback can write to the running orbit.
export function evolve(seed, end, min, max, flips) {
  const origin = min - end;
  const initial = Uint8Array.from({length: max - min + 1 + 2 * end}, (_, i) => get(seed, origin+i));
  const rows = [initial];
  for (let t = 1; t <= end; ++t) {
    let prev = rows[t-1];
    const flip = flips?.get(t-1);
    if (flip !== undefined) {
      prev = prev.slice();
      for (const site of Array.isArray(flip) ? flip : [flip]) {
        const index = site - origin - (t-1);
        if (index < 0 || index >= prev.length) throw new Error("Flip outside cone");
        prev[index] ^= 1;
      }
    }
    const next = new Uint8Array(prev.length - 2);
    for (let i = 0; i < next.length; ++i) next[i] = prev[i] ^ (prev[i+1] | prev[i+2]);
    rows.push(next);
  }
  const cell = (t, x) => rows[t][x-origin-t];
  const read = (t, x, length) => rows[t].subarray(x-origin-t, x-origin-t+length).join("");
  return {seed, end, cell, read, origin, rows, flips};
}

const reverse = s => [...s].reverse().join("");
const bits = s => /^[01]+$/.test(s);
export const fields = ab => "10" + ab[0] + "1" + ab[0].repeat(2) + "0" + ab[1];

// Invert the command stream once, before tick zero. The inverse uses no
// payload bits. See Commands.restore for finite support of this construction.
export function drive(pulses, data) {
  const width = pulses.length * 28;
  let bg = Uint8Array.from(CARRIER, Number);
  for (let t = 0; t < pulses.length % 4; t++) {
    bg = bg.map((v, i) => bg[(i+26)%28] ^ (bg[(i+27)%28] | v));
  }
  const patch = Uint8Array.from({length: width}, (_, j) => bg[(28-j%28)%28]);
  for (let k = pulses.length-1; k >= 0; --k) {
    let u = pulses[k] & 1, v = pulses[k] >> 1;
    for (let j = 0; j < width; j++) {
      const y = patch[j];
      patch[j] = v;
      const l = y ^ (u | v);
      v = u;
      u = l;
    }
  }
  return row(patch.reverse().join("") + data, 1-width, CARRIER[0]+reverse(CARRIER.slice(1)));
}

export const INPUTS = ["00","10","01","11"];
// This independent truth table is used only to verify sampled cells.
export function expected(hex, ab) {
  const g = parseInt(hex, 16), a = +ab[0], b = +ab[1];
  const first = [3,12].includes(g) ? a : [6,9].includes(g) ? a^1 : 0;
  return String(first) + ((g >> (a+2*b)) & 1);
}

export function program(raw, input) {
  const code = raw.replace(/\s/g, "").toUpperCase();
  if (!/^[0-9A-F]{1,128}$/.test(code)) throw Error("Use 1–128 hexadecimal instructions (0–9 or A–F).");
  if (!bits(input) || input.length !== 2) throw Error("Choose two initial bits.");
  let pulses = "";
  const ops = Array.from(code, hex => {
    const gate = GATES[parseInt(hex,16)], start = pulses.length;
    pulses += gate.pulses;
    return {...gate, start, end: pulses.length};
  });
  const sim = evolve(drive(pulses, fields(input)), pulses.length, -pulses.length-160, 160);
  const state = t => "" + sim.cell(t, 3-t) + sim.cell(t, 8-t);
  let output = "";
  for (const op of ops) {
    op.before = state(op.start);
    op.after = state(op.end);
    if (op.after !== expected(op.hex, op.before) || sim.read(op.end, 1-op.end, 8) !== fields(op.after)) {
      throw Error("Register check failed at tick " + op.end);
    }
    output += op.after[1];
  }
  const completed = t => {
    const index = ops.findIndex(op => op.end > t);
    return index === -1 ? ops.length : index;
  };
  return {...sim, code, input, ops, pulses, state, completed, output,
    checkpoints: [0, ...ops.map(op => op.end)],
    center: t => 4-t, regions: t => [[-1-t,2,"pulse"],[1-t,8,"data"]]};
}

// The experiments have different seeds, clocks and physical readers. All use
// the same infinite-line dynamics. Each reader samples an already evolved row.
const tile = "00001000111000", long = tile+"111111";
const wireCode = {"0": tile+tile+long, "1": tile+long+tile, "_": long+tile+tile};
const detectors = {"000000100":"0", "001111110":"1", "001110000":"_"};

function clockSeed(word) {
  const taps = [3,8,29,400].slice(0,word.length);
  const width = taps.at(-1)+1, start = [2,2,31,501][word.length-1];
  const advance = line => line.map((b,i) => (line[i-2]||0)^((line[i-1]||0)|b));
  let line = new Uint8Array(width);
  line[0] = 1;
  for (let i=0; i<start; ++i) line = advance(line);
  const order = [], seeds = [];
  for (let i=0; i<(1<<word.length); ++i) {
    order.push(taps.map(j => line[j]).join(""));
    seeds.push(line.join(""));
    line = advance(line);
  }
  const readLeft = (sim,t) => taps.map(j => sim.cell(t,j-t)).join("");
  function readRight(sim,t) {
    const block = Uint8Array.from(sim.read(t,t,width)+"00", Number);
    for (let k=0; k<t; k++) {
      for (let j=width-1; j>=0; --j) block[j] ^= block[j+1] | block[j+2];
    }
    return taps.map(j => block[j]).join("");
  }
  return {taps, width, order, seed:row(seeds[order.indexOf(word)]), readLeft, readRight};
}

export function experiment(kind, input, gate=6) {
  if (!bits(input)) throw Error("Use only zeros and ones.");
  let seed, end, regions, center, observe, pulses = "", checkpoints = [0], span=65;
  const check = (min,max=min) => {
    if (input.length < min || input.length > max) throw Error("Enter " + (min===max ? min : min+"–"+max) + " bits.");
  };
  const range = (n, step, start=0) => Array.from({length:n},(_,i)=>start+i*step);
  switch (kind) {
    case "unary": {
      check(2,64);
      if (!Number.isInteger(gate) || gate<0 || gate>15) throw Error("Choose a gate.");
      for (const c of input.slice(1)) pulses += "3102"[(gate >> (2*Number(c))) & 3];
      seed=drive(pulses,input[0]); end=pulses.length; center=t=>1-t;
      regions=t=>[[-1-t,2,"pulse"],[1-t,1,"data"]];
      checkpoints=range(end+1,1);
      observe=(s,t)=>["Running bit",s.cell(t,1-t), t===end ? "All input bits consumed." :
        "Next bit "+input[t+1]+" selects pulse "+pulses[t]+" · "+["hold","invert","set to 1","set to 0"][pulses[t]]+"."];
      break;
    }
    case "nand": {
      check(2,32);
      pulses=GATES[7].pulses;
      for (const c of input.slice(2)) pulses += LOAD[c]+GATES[7].pulses;
      pulses += "0";
      seed=drive(pulses,fields(input)); end=pulses.length+16; center=t=>4-t;
      regions=t=>t<pulses.length ? [[-1-t,2,"pulse"],[1-t,8,"data"]] : [[8-t,1,"data"]];
      for (let j=0;j<input.length-1;j++) {
        if(j) checkpoints.push(12*j);
        checkpoints.push(7+12*j);
      }
      checkpoints.push(...range(5,4,pulses.length));
      observe=(s,t)=>{
        const j=Math.floor(t/12);
        if(t>=pulses.length) {
          const last=t-(t-pulses.length)%4;
          return ["Persistent output",s.cell(last,8-last),"Sampled at tick "+last+". The reader moves four sites left every four ticks."];
        }
        if(t%12===7) return ["NAND output",s.cell(t,8-t),"Folded the first "+(j+2)+" bits. A is now clear."];
        if(t%12>7) return ["Loading A",input[j+2],"Pulse "+LOAD[input[j+2]]+" loads the next operand while preserving B."];
        return ["NAND "+(j+1),s.cell(12*j,3-12*j)+" NAND "+s.cell(12*j,8-12*j),"Read B at tick "+(7+12*j)+" after seven pulses."];
      };
      break;
    }
    case "carrier":
      check(2); end=31;
      seed=row("0"+input[0]+CARRIER.slice(2,8)+input[1],0,reverse(CARRIER));
      center=t=>5-t;
      regions=t=>t===0 ? [[1,1,"pulse"],[8,1,"pulse"]] : t===4 ? [[4,1,"data"]] : [[8-t,1,"data"]];
      checkpoints=[0,4,...range(7,4,7)];
      observe=(s,t)=>{
        if(t<4) return ["Inputs",input,"Watch sites 1 and 8 interact."];
        const last=t<7?4:t-(t-7)%4;
        return [t<7?"AND":"NAND",s.cell(last,8-last),"Sample at site "+(8-last)+" on tick "+last+"."];
      };
      break;
    case "toffoli":
      check(3); end=16;
      seed=row(input.slice(0,2)+"1"+input[2]); center=t=>t+1;
      regions=t=>[[t,1,"data"],[t+1,3,"pulse"]];
      checkpoints=range(9,2);
      observe=(s,t)=>{
        const k=t-t%2;
        return ["X · A · B",""+s.cell(k,k)+s.cell(k,k+1)+s.cell(k,k+3),"At tick "+k+", X has been targeted "+k/2+" times. A and B stay fixed."];
      };
      break;
    case "wire": {
      check(1,16); end=48*input.length;
      const data=Array.from(reverse(input),b=>wireCode[b]).join("");
      seed=row(data,48-data.length,reverse(wireCode._),wireCode._); center=()=>30;
      regions=()=>[[26,9,"data"]]; checkpoints=range(input.length+1,48);
      observe=(s,t)=>{
        const window=s.read(t,26,9), v=detectors[window];
        return ["Fixed reader",v==="_"?"Blank":v??"Quiet",window+" at sites 26–34. "+(v===undefined ? "Between samples." : "Symbol "+(t/48+1)+".")];
      };
      break;
    }
    case "counter":
    case "copies": {
      check(1,4);
      const {seed:initial,taps,width,order,readLeft,readRight}=clockSeed(input);
      seed=initial; end=kind==="copies"?Math.ceil(width/2)+15:2*order.length;
      center=t=>kind==="copies" ? (width-1)/2 : (width-1)/2-t;
      span=kind==="copies"?width+2*end+12:Math.max(33,width+8);
      regions=t=>[...taps.map(j=>[j-t,1,"data"]),...(kind==="copies"?[[t,width,"pulse"]]:[])];
      checkpoints=kind==="copies"?[0,Math.ceil(width/2),end]:range(end+1,1);
      observe=(s,t)=>{
        const left=readLeft(s,t), phase=order.indexOf(left);
        if(kind==="counter") return ["Counter phase",phase+" / "+(order.length-1),"Tap values "+left+" at offsets "+taps.join(", ")+". A lookup converts the pattern to a count."];
        const value=order[(phase+order.length-t%order.length)%order.length];
        return ["Left · right",value+" · "+readRight(s,t),2*t>=width ? "The two readers are now disjoint." : "The windows separate at tick "+Math.ceil(width/2)+"."];
      };
      break;
    }
    default: throw Error("Unknown experiment.");
  }
  const sim=evolve(seed,end,-end-span-160,401+end+span+160);
  return {...sim,kind,input,center,regions,checkpoints,span,pulses,observe:t=>observe(sim,t)};
}
