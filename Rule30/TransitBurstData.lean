import Rule30.TransitBurstCache

/-!
The two phases of the finite program, followed by a table with one byte
per port value. A byte contains the cells below V through the first high
address, for an even high register. Odd parity complements its last cell.
The kernel checks the entire boundary, the cache and every guard cell.
-/
namespace Rule30.Transit.Burst

def width := 201

def rail (s : Bool) : Nat :=
  if s then 0x13ccc5ad6c4fd6227393df3bb06d0aebb03623ab4c45fd745c
  else 0x13ccc5ad6c4fd6227393df3bb06d0aebb036b1e09ae721cec6

def pads : Nat := 0x1050200000101010000000404050300010602010100010305060500000100

namespace Port

def code (p : Port) := 8*p.d.toNat+4*p.e.toNat+2*p.q.toNat+p.v.toNat
def index (p : Port) := 16*p.s.toNat+p.code
def word (p : Port) := (rail p.s <<< 4) ||| p.code
def addr (p : Port) : Nat := if p.anchor.e then 3 else 1
def head (p : Port) : Int := 4-↑p.addr
def pad (p : Port) := (pads >>> (8*p.index)) &&& 255

variable (p : Port)

theorem positive : 0<p.addr := by
  unfold addr
  split <;> decide

theorem route (a : p.carry=true) : p.head=(if p.e then 1 else 3) := by
  rw [head,addr,p.this a]
  cases p.e <;> decide

theorem stays : p.step.addr=p.addr := by rw [addr,keep];rfl

theorem literals : ∀ s d e q v : Bool,
    let p : Port := ⟨s,d,e,q,v⟩
    p.word<2^width ∧ p.word.testBit 4=false ∧ p.word.testBit 5= !s ∧
    (s=true → p.word.testBit 6=true) ∧ p.word.testBit 3=d ∧
    p.word.testBit 2=e ∧ p.word.testBit 1=q ∧ p.word.testBit 0=v ∧
    p.word >>> 4=rail s := by decide +kernel

theorem small : p.word<2^width := (literals p.s p.d p.e p.q p.v).1

theorem header : p.word >>> 4=rail p.s := (literals p.s p.d p.e p.q p.v).2.2.2.2.2.2.2.2

end Port

namespace Cache

def payload (c : Cache) := (c.p.word <<< c.p.addr) ||| (c.p.pad ^^^ c.b.toNat)
def fire (c : Cache) :=
  c.payload.testBit 4 && !c.payload.testBit 3 && !c.payload.testBit 2 && !c.payload.testBit 1

variable (c : Cache)

theorem stable (n : Nat) : (c.after n).p.addr=c.p.addr := by rw [Port.addr,keep];rfl

private theorem encoding : ∀ s d e q v b : Bool,
    let c : Cache := ⟨⟨s,d,e,q,v⟩,b⟩
    c.payload >>> c.p.addr=c.p.word ∧ c.payload.testBit 0=(c.p.pad.testBit 0 ^^ b) ∧
    c.fire=c.p.carry ∧ (c.p.carry=true →
      c.payload.testBit 0= !b ∧ c.step.payload.testBit 0=b) := by decide +kernel

theorem upper : c.payload >>> c.p.addr=c.p.word :=
  (encoding c.p.s c.p.d c.p.e c.p.q c.p.v c.b).1

theorem first_bit : c.payload.testBit 0=(c.p.pad.testBit 0 ^^ c.b) :=
  (encoding c.p.s c.p.d c.p.e c.p.q c.p.v c.b).2.1

theorem reaches : c.fire=c.p.carry :=
  (encoding c.p.s c.p.d c.p.e c.p.q c.p.v c.b).2.2.1

theorem cache (h : c.p.carry=true) :
    c.payload.testBit 0= !c.b ∧ c.step.payload.testBit 0=c.b :=
  (encoding c.p.s c.p.d c.p.e c.p.q c.p.v c.b).2.2.2 h

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
private theorem clock : ∀ s d e q v b : Bool,
    let c : Cache := ⟨⟨s,d,e,q,v⟩,b⟩
    evolve c.payload 128=c.step.payload := by decide +kernel

theorem verified : evolve c.payload 128=c.step.payload :=
  clock c.p.s c.p.d c.p.e c.p.q c.p.v c.b

end Cache
end Rule30.Transit.Burst
