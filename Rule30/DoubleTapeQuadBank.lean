import Rule30.DoubleTapeQuadArithmetic

/-!
The four station labels encode the four possible surviving triples
of borrows on every nonempty byte prefix. The three words measured
from any consecutive bank trace therefore join into full-width
subtractions. The byte rows may be separated by reporting guards.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Quad.Arithmetic
open Two.Feedback
open Five.Triple (Kind Flags)
open Five.PairLatch (value)
set_option Elab.async false

structure Bank where
  bytes : Nat → Byte
  more : Nat

namespace Bank

def n (u : Bank) := u.more+1
def lower (u : Bank) : Nat → List Bool
  | 0 => []
  | i+1 => u.lower i++(u.bytes i).bits
def bits (u : Bank) := u.lower u.n
def amount (u : Bank) := value u.bits
def modulus (u : Bank) := 2^u.bits.length
def mode (p : Kind) (i : Nat) := if i=0 then p else Kind.high
def script (u : Bank) (p : Kind) : Stream := fun i => (u.bytes i).loop (mode p i)
def state (u : Bank) (p : Kind) (q : State) := Stream.state (u.script p) q
def next (u : Bank) (p : Kind) (q : State) := u.state p q u.n
def rows (x : Row) (span delay : Nat) (i : Nat) := run x (span*i+delay)

theorem length (u : Bank) (i : Nat) : (u.lower i).length=8*i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [lower,List.length_append,ih,Byte.width,Nat.mul_succ]

theorem bound (u : Bank) : 2≤u.bits.length := by
  rw [bits,length,n];omega

theorem period (u : Bank) (p : Kind) (i : Nat) : (u.script p i).period=9170 := Byte.period _ _

theorem clock (u : Bank) (p : Kind) (i : Nat) : Stream.clock (u.script p) i=9170*i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Stream.clock,ih,period,Nat.mul_succ]

theorem step (u : Bank) (p : Kind) (q : State) (i : Nat) :
    u.state p q (i+1)=(u.bytes i).next (mode p i) (u.state p q i) :=
  Byte.apply_loop _ _ _

theorem carried (u : Bank) (p : Kind) (q : State) (i : Nat) :
    (mode p i).flags (u.state p q i)=(p.flags q).next (u.lower i) ∧
    u.state p q (i+1)=((p.flags q).next (u.lower (i+1))).state := by
  have m : (mode p i).flags (u.state p q i)=(p.flags q).next (u.lower i) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [step]
      change Flags.decode ((u.bytes i).next (mode p i) (u.state p q i))=_
      rw [Byte.recovers,Byte.output,ih,lower,(Flags.append _ _ _).2.2.2]
  refine ⟨m,?_⟩
  rw [step,Byte.next,Byte.output,m,lower,(Flags.append _ _ _).2.2.2]

theorem answer (u : Bank) (p : Kind) (q : State) :
    u.next p q=((p.flags q).next u.bits).state := (u.carried _ _ u.more).2

theorem initial (u : Bank) : (u.next .initial 3).val=min u.amount 3 := by
  rw [u.answer]
  change ((Flags.requests 3).next u.bits).state.val=_
  rw [Flags.shortage 3 _ u.bound,show (3:State).val=3 by rfl,amount]
  omega

theorem alternate (u : Bank) : (u.next .initial 0).val=3-(1-u.amount) := by
  rw [u.answer]
  exact Flags.shortage 1 u.bits u.bound

theorem relay (u : Bank) (q : State) : (u.next .relay q).val=3-(q.val-u.amount) := by
  rw [u.answer]
  exact Flags.shortage q _ u.bound

theorem success (u : Bank) (q : State) : u.next .relay q=3 ↔ q.val≤u.amount := by
  rw [Fin.ext_iff,u.relay,show (3:State).val=3 by rfl]
  omega

def samples (p : Kind) (x : Nat → Row) (f : Kind → Row → Nat → List Bool) : Nat → List Bool
  | 0 => []
  | i+1 => samples p x f i++f (mode p i) (Byte.issued (x i)) 8

def word (u : Bank) (p : Kind) (x : Nat → Row) (f : Kind → Row → Nat → List Bool) :=
  samples p x f u.n

def trace (u : Bank) (p : Kind) (x : Nat → Row) (q : State) (m : Nat) :=
  ∀ i<m, (u.bytes i).Trace (mode p i) (x i) (u.state p q i)

variable {u : Bank} {p : Kind} {x : Nat → Row} {q : State} {i : Nat}

theorem sampled (h : u.trace p x q i) :
    let r := p.flags q
    samples p x Kind.source i=u.lower i ∧
    samples p x Kind.first i=r.first (u.lower i) ∧
    samples p x Kind.second i=r.second (u.lower i) ∧
    samples p x Kind.third i=r.third (u.lower i) := by
  induction i with
  | zero => exact ⟨rfl,rfl,rfl,rfl⟩
  | succ i ih =>
    obtain ⟨a,b,c,d⟩ := ih (fun j e => h j (by omega))
    have y := h i (by omega)
    obtain ⟨l,m,r,_⟩ := (p.flags q).append (u.lower i) (u.bytes i).bits
    simp only [samples,a,b,c,d,y.input,y.first,y.second,y.third,(u.carried p q i).1,
      lower,l,m,r]
    simp

theorem words (h : u.trace p x q u.n) :
    let r := p.flags q
    u.word p x Kind.source=u.bits ∧
    u.word p x Kind.first=r.first u.bits ∧
    u.word p x Kind.second=r.second u.bits ∧
    u.word p x Kind.third=r.third u.bits := sampled h

theorem subtracted (h : u.trace p x q u.n) :
    let r := p.flags q
    (value (u.word p x Kind.third)+r.b.toNat+r.c.toNat+r.f.toNat)%u.modulus=u.amount := by
  rw [(words h).2.2.2]
  exact Five.Triple.difference _ _ _ _

theorem debited (a : u.trace .initial x 3 u.n) :
    (value (u.word .initial x Kind.third)+3)%u.modulus=u.amount := subtracted a

theorem charged (a : u.trace .relay x q u.n) :
    (value (u.word .relay x Kind.third)+q.val)%u.modulus=u.amount := by
  have z := subtracted a
  change (value _+(Five.Triple.Four.B q).toNat+(Five.Triple.Four.C q).toNat+
    (Five.Triple.Four.F q).toNat)%u.modulus=u.amount at z
  rwa [Nat.add_assoc,Nat.add_assoc,←Nat.add_assoc _ (Five.Triple.Four.C q).toNat,
    Five.Triple.units] at z

theorem streams (u : Bank) (p : Kind) (q : State) :
    let r := Stream.input (u.script p) q
    u.trace p (rows r 9170 0) q u.n ∧ read (run r (9170*u.n))=u.next p q := by
  refine ⟨?_,?_⟩
  · intro j _
    have e := (Stream.execute (u.script p) q j).1
    rw [u.clock] at e
    exact (Byte.send (u:=u.bytes j) (p:=mode p j) e.prepared e.2).1
  rw [←u.clock,Stream.read]
  rfl

end Bank
end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Quad.Arithmetic
