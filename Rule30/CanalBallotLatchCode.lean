import Rule30.CanalBallotLatchLogic

/-! Exact low words for the two incoming contacts. Before the
second arrival, an entire column agrees across both veto choices. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Latch
open Gate (toward)
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 7600

def stock : Nat := 0x9d839cbde2726273c21bcfdbce3394382439ae7b263f2751c4fda0fcad37825883d2e863e6e20780
def data (a v : Bool) := stock+(a.toNat <<< 5)+(v.toNat <<< 13)
def bank (a v : Bool) := 0xb43a3761b3+(data a v <<< 41)
def front (a v : Bool) := Gate.advance 223 12 (bank a v)
def contact (a v e : Bool) := Gate.alter (front a v) 12 e
def result (a v e : Bool) := a && !(v ^^ e)
def delay (e : Bool) := if e then 88 else 114
def due (e : Bool) := 223+delay e
def lap (i : Nat) := 180+13*i
def present (i : Nat) := if i%2=1 then 0x574 else 0x974

def same : Nat → Nat → Nat → Nat → Bool
  | 0,_,_,_ => true
  | n+1,t,z,w => (z.testBit 5 == w.testBit 5) &&
      same n (t+1) (Watched.tick (clock t) z) (Watched.tick (clock t) w)

variable {n t k z w : Nat}

theorem sameAt (h : same n t z w=true) (l : k<n) :
    (Gate.advance k t z).testBit 5=(Gate.advance k t w).testBit 5 := by
  induction n generalizing k t z w with
  | zero => omega
  | succ n ih =>
    rw [same,Bool.and_eq_true,beq_iff_eq] at h
    cases k
    · exact h.1
    rw [Gate.advance,Gate.advance]
    exact ih h.2 (by omega)

theorem initialPart (h : toward n t z w=true) (l : k≤n) :
    toward k t z (Gate.advance k t z)=true := by
  induction k generalizing n t z with
  | zero => simp [toward,inspect,Gate.advance]
  | succ k ih =>
    cases n
    · omega
    rw [toward,inspect,Bool.and_eq_true] at h
    rw [toward,inspect,Bool.and_eq_true,Gate.advance]
    exact ⟨h.1,ih h.2 (by omega)⟩

theorem earlierInput : ∀a v : Bool,
    toward 223 12 (bank a v) (front a v)=true ∧
    same 223 12 (bank a v) (bank a false)=true := by decide +kernel

theorem incoming : ∀a v e : Bool,
    contact a v e%2^13=word a (v ^^ e) ∧
    (result a v e=true → inspect sends (delay e) 235 (contact a v e)=true) := by
  decide +kernel

theorem stored : ∀a v : Bool,∀i : Fin 4,
    let z := Gate.advance (lap i.val) 12 (bank a v)
    z.testBit 5=a ∧ (a=true → z%2^12=present i.val) := by decide +kernel

theorem activeLaps : ∀v : Bool,∀i : Fin 6,
    let n := 9+13*i.val
    let z := Gate.advance n 235 (contact true v v)
    (v=false ∨ i.val<4) →
      z%2^12=(if v=false ∧ i.val=1 then 0x574 else 0x974) := by decide +kernel

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Latch
