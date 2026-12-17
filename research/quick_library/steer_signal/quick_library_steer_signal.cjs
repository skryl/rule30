// node quick_library_steer_signal.cjs
// All bits below are packed in increasing physical order, low end first.
"use strict"

function check(ok, note = "failed check") {
  if (!ok) throw new Error(note)
}

const plate = 0x616731d99ced277392fc8e7f03e9c0c217n
const bit = (x, i) => Number(x >> BigInt(i) & 1n)
const base = i => bit(plate, (i % 137 + 137) % 137)
const local = (a, b, c) => a ^ (b | c)
const alarm = (x, t) => x[t] === 1 && x[t+1] === 0 && x[t+11] === 0

function checkPlate() {
  for (let i=0; i<137; i++) {
    check(local(base(i-1), base(i), base(i+1)) === base(i-25))
    check(!(base(i) && !base(i-25) && !base(i-275)), "false report")
  }
  // All three-bit tests of shorter span occur in the silent trace.
  for (let b=2; b<11; b++) for (let a=1; a<b; a++) {
    const found = new Set()
    for (let i=0; i<137; i++)
      found.add(4*base(i) + 2*base(i-25*a) + base(i-25*b))
    check(found.size === 8, "shorter triple")
  }
}

// Follow a known interval of the westbound marker. Discard cells whose
// next value could depend on unknown data. On the right boundary, if
// the current cell is 1, either value of its right neighbor gives 1
// in the OR. No boundary condition is imposed on any unknown site.
function crossing(j) {
  let lo=-48
  let row=[]
  for (let i=lo; i<j; i++) row.push(base(i-j))
  row.push(0,0,0,1)
  const trace=[]
  for (let t=0; t<=48; t++) {
    check(0 <= -lo && -lo < row.length, "unknown sample at " + [j,t])
    trace.push(row[-lo])
    if (t>=11 && alarm(trace,t-11)) return t-11
    const next=[]
    for (let i=1; i<row.length-1; i++)
      next.push(local(row[i-1], row[i], row[i+1]))
    if (row.at(-1) === 1) next.push(row.at(-2) ^ 1)
    row=next
    lo++
  }
  throw new Error("no signal at distance " + j)
}

function advance(w) {
  let x=(w<<10n)|0x2a9n
  for (let k=0; k<11; k++) x^=(x>>1n)|(x>>2n)
  return x
}
function trigger(w) {
  return w%32n===19n || w%64n===37n || w%128n===69n
}

// Direct Rule 30 on the entire finite light cone, independently of advance.
function replay(w, bound) {
  const lo=-137-bound
  const pos=i=>BigInt(i-lo)
  let x=(0x2a9c7f2an | w<<30n)<<pos(19)
  for (let i=lo; i<19; i++) x|=BigInt(base(i-19))<<pos(i)
  const trace=[]
  let pair=null, signal=null, turn=null, escape=null
  for (let t=0; t<=bound; t++) {
    trace.push(bit(x,-lo))
    if (pair===null && trace[t]!==bit(x,-137-lo)) pair=t
    if (signal===null && t>=11 && alarm(trace,t-11)) signal=t
    if (t%11===0 && turn===null && escape===null) {
      const n=t/11
      check(x>>pos(19+n) === (0x2a9c7f2an | w<<30n), "word mismatch")
      if (trigger(w)) turn=n
      if (w%4n===2n) escape=n
      w=advance(w)
    }
    x=(x<<1n)^(x|(x>>1n))
  }
  return {turn,escape,pair,signal}
}

checkPlate()
const offsets=Array.from({length:19}, (_,i)=>crossing(3+i))
check(offsets.join() === "6,4,4,2,12,15,16,14,14,12,13,16,17,18,31,25,37,29,30")
const data=0x47899649282e86f000000001c5b8n
const cases=[116152n,116152n^(1n<<113n),data,data^(1n<<134n)]
const rows=cases.map(w=>replay(w,850))
const expected=[[18,null,418,418],[null,18,null,null],[23,null,482,485],[null,23,null,null]]
check(JSON.stringify(rows.map(r=>[r.turn,r.escape,r.pair,r.signal]))===JSON.stringify(expected))
console.log({offsets, rows})
