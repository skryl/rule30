// Direct synchronized Queue observer. Run as "node forward_bounce.mjs".
// Proof-only arithmetic and input preparation are outside the observer.
const requireThat = (cond, msg) => { if (!cond) throw Error(msg) }
const reverse = w => [...w].reverse().join('')
const body = w => [...w].reverse().reduce((n,b) => 8*n + 4 + 2*Number(b),0)
function digits(z) {
  let w = ''
  for (; z; z = Math.floor(z/8)) {
    requireThat([4,6].includes(z%8),'invalid program record')
    w += z%8===6 ? '1' : '0'
  }
  return w
}

// Left end of a clipped exact moving ray suffix is packed at bit zero.
// Its unseen left neighbors can have no effect on this suffix.
function orbit(rules, word, full) {
  const count = rules.map(r => body(r)/2)
  const width = Math.max(1,Math.ceil(Math.log2(1+Math.max(...count))))
  const data = count.map(n => reverse(n.toString(2).padStart(width,'0'))).join('')
  const d = data.length, P = 16 * 2**d, S = body(word)+1
  const depth = 224
  let z = BigInt('0b1'+reverse(data)+'1') << BigInt(depth), tick = 0
  // Optional independent full unshifted Rule 30 row, physical site i at bit i+tick.
  let row = BigInt('0b1'+reverse(data)+'1')
  function step() {
    ++tick
    z ^= (z>>1n) | (z>>2n)
    if (full) {
      row = (row<<2n) ^ ((row<<1n) | row)
      const cut = row >> BigInt(2*tick-depth)
      requireThat(cut===z,'full-row replay')
    }
  }
  for (let k=0;k<P*S+1;++k) step()
  function suffix(a) {
    requireThat(a<=depth,'widen the tested suffix')
    return z >> BigInt(depth-a)
  }
  function bit(a) { return Number(suffix(a)&1n) }
  // Width test on the current suffix only. No coordinate lookup in the test.
  function narrow(a) {
    const y = suffix(a)
    return !y || (y>>BigInt(d+4)) < (y & -y)
  }
  return {step,bit,narrow,d,P,tick:()=>tick,S}
}

// The pair sees two adjacent cells on the present ordinary tick.
// Its ray index is kept by the simulator, not available to the controller.
function pair({bit,narrow}) {
  let a = 2, mode = 'off', phase = 0
  function arm() { mode='wait'; phase=0 }
  function walk() {
    if (mode==='wait' && bit(a)) mode=bit(a+1)?'left':'follow'
    if (mode!=='follow') return
    if (!bit(a)) mode='right'
    else if (bit(a+1)) mode='left'
    else a+=2
  }
  function sample() {
    if (mode==='off') return null
    phase=(phase+1)%7
    if (mode==='follow') {
      if (!bit(a)) mode='right'
      else if (bit(a+1)) mode='left'
    }
    if (mode!=='left' && mode!=='right') return null
    if (!narrow(a+Number(mode==='left'))) return null
    mode='off'
    return phase
  }
  return {arm,walk,sample}
}

function read(sensor,phase,second) {
  if (phase===1) return second?'0':'1'
  if (phase===2 && !second) { sensor.arm(); return '?' }
  if (phase===4 && second) return ''
  throw Error('invalid sensor phase')
}

// Only the moving pair(s), strobe pulses and one origin flag are available.
// Initialization reads a fixed-width physical program header.
function receiver(wire,size,report) {
  const {P,d,bit,step} = wire
  const rear=pair(wire), front=pair(wire)
  const table=[], width=d/size
  for (let i=1;i<=P;++i) {
    step()
    if (i===2*(2**d)-1) {
      for (let j=0;j<size;++j) {
        let u=0
        for (let k=0;k<width;++k) u+=bit(-1-j*width-k)*2**k
        table.push(digits(2*u))
      }
    }
  }
  rear.arm()
  let steady=false, rearSecond=false, frontSecond=false
  let mode='prepare', speed=16, x=0, rest='', phase=0
  function open() { front.arm(); mode='read'; frontSecond=false; report('open',phase) }
  function write() {
    if (rest==='') open()
    else { speed=16; mode='append' }
  }
  function advance() {
    for (let i=0;i<P;++i) {
      rear.walk()
      front.walk()
      if (i<Math.abs(speed)) x+=Math.sign(speed)
      step()
    }
    const r=rear.sample(), f=front.sample()
    let bell=false
    if (r!==null) {
      if (!steady) {
        const value=read(rear,r,rearSecond)
        rearSecond=value==='?'
        steady=value===''
      }
      bell=steady
      rear.arm()
    }
    if (bell) report('bell')
    if (mode==='prepare' && bell) { mode='back'; speed=-16 }
    else if (mode==='back' && bell) { mode='align'; speed=16 }
    else if (mode==='align' && x===0) { speed=0; open() }
    else if (mode==='append' && bell) { speed=-10-Number(rest[0]); mode='bend' }
    else if (mode==='bend' && bell) { speed=0; mode='wait' }
    else if (mode==='wait' && bell) { speed=16; mode='home' }
    else if (mode==='home' && x===0) {
      report('put',rest[0])
      rest=rest.slice(1)
      speed=0
      write()
    }
    else if (mode==='read' && f!==null) {
      const value=read(front,f,frontSecond)
      frontSecond=value==='?'
      if (!frontSecond) {
        report('head',value)
        if (value==='') return true
        rest=value==='1'?table[phase]:''
        phase=(phase+1)%size
        write()
      }
    }
    return false
  }
  return advance
}

// Independent event checker sees the arithmetic and the source.
function check(rules,input,maxTick,full=false) {
  const w=orbit(rules,input,full), {P,S}=w
  let tape=input, n=0, next='', bells=0, ended=false
  const date=()=>16*8**(n+tape.length)+(body(tape)+2)*8**n
  const events=[]
  function verify(kind,value) {
    const t=(w.tick()-1)/P
    if (kind==='bell') {
      requireThat(t===8**(input.length+1)*2**bells,'bell')
      bells++
    } else if (kind==='open') {
      requireThat(t===date() && !next && value===n%rules.length,'opening')
    } else if (kind==='put') {
      requireThat(next[0]===value,'appended letter')
      next=next.slice(1)
      tape+=value
      requireThat(t===date(),'append date')
    } else {
      events.push([P*(t-S),n,value,tape])
      requireThat(value===tape.slice(0,1),'readout')
      if (!value) requireThat(t===24*8**n,'halt')
      else {
        next=value==='1'?rules[n%rules.length]:''
        tape=tape.slice(1)
        ++n
        requireThat(t===date(),'pop date')
      }
    }
  }
  const run=receiver(w,rules.length,verify)
  while (w.tick()<maxTick && !ended) ended=run()
  return {rules,input,events,bells,ended}
}
function suite() {
  const tests=[]
  for(let j=0;j<=3;j++) for(let k=0;k<2**j;k++) {
    const w=j?k.toString(2).padStart(j,'0'):''
    tests.push(check([''],w,400000,j<=1))
  }
  tests.push(check(['1','0'],'1',3200000))
  tests.push(check(['0'],'1',1000000))
  tests.push(check(['','0'],'01',3200000))
  tests.push(check([''],'0101',3150000))
  requireThat(tests.every(t=>t.ended),'test window too short')
  return tests
}

console.log(suite());
