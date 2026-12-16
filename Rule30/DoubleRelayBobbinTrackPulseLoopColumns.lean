import Rule30.DoubleRelayBobbinTrackPulseGap
import Rule30.Plan.Packed

/-! Repeated primary visits at two fixed spacings. Western columns are
computed as temporal words, by cyclic bit operations. -/
namespace Rule30.DoubleRelay.Bobbin.Track.PulseGap.Loop
open Plan Rule30.Plan.Packed
set_option Elab.async false

def span (slow : Bool) := if slow then 20 else 18
def period (slow : Bool) := if slow then 155 else 1962
def frame (slow : Bool) := if slow then 1500 else 40

def plan (slow : Bool) : Plan where
  ask t := decide (t%span slow=0)
  pair := true
  apart s t a b l := by
    cases slow <;> simp [span] at a b <;> omega

theorem ask (slow : Bool) (k : Nat) : (plan slow).ask (span slow*k)=true := by
  simp [plan]

theorem starts (slow : Bool) (t : Nat) :
    (plan slow).clock t = decide (t%span slow ≠0 ∧ t%span slow ≠8) := by
  simp only [plan,clock,retry]
  apply Bool.eq_iff_iff.mpr
  cases slow <;> simp [span] <;> omega

def rotate (slow : Bool) (v : Nat) :=
  ((v >>> 1) &&& ones (span slow-1)) ||| ((v &&& 1) <<< (span slow-1))

def update (slow : Bool) (c : Nat × Nat) : Nat × Nat :=
  (rotate slow c.1 ^^^ (c.1 ||| c.2),c.1)

def columns (slow : Bool) : Nat → Nat × Nat
  | 0 => (2^span slow-258,0)
  | d+1 => update slow (columns slow d)

def field (slow : Bool) (d t : Nat) :=
  (columns slow d).1.testBit (t%span slow)

theorem rotate_at (slow : Bool) (v t : Nat) :
    (rotate slow v).testBit (t%span slow)=v.testBit ((t+1)%span slow) := by
  rw [rotate,Nat.testBit_or,Nat.testBit_and,ones_bit,Nat.testBit_shiftRight,
    Nat.testBit_shiftLeft,Nat.testBit_and]
  by_cases l : t%span slow<span slow-1
  · have n : ¬span slow-1≤t%span slow := Nat.not_le_of_lt l
    have s : 1+t%span slow=(t+1)%span slow := by cases slow <;> simp [span] at * <;> omega
    simp [l,n,s]
  · have e : t%span slow=span slow-1 := by cases slow <;> simp [span] at * <;> omega
    have a : (t+1)%span slow=0 := by cases slow <;> simp [span] at * <;> omega
    simp [e,a]

theorem start (slow : Bool) (t : Nat) : field slow 0 t=(plan slow).clock t := by
  rw [starts]
  cases slow with
  | false =>
    exact (by decide +kernel : ∀i : Fin 18,(2^18-258:Nat).testBit i.val=
      decide (i.val≠0 ∧ i.val≠8)) ⟨t%18,by omega⟩
  | true =>
    exact (by decide +kernel : ∀i : Fin 20,(2^20-258:Nat).testBit i.val=
      decide (i.val≠0 ∧ i.val≠8)) ⟨t%20,by omega⟩

theorem fields (slow : Bool) (d t : Nat) :
    field slow d t=(plan slow).west d t := by
  match d with
  | 0 => exact start _ _
  | 1 =>
    change (rotate slow (columns slow 0).1 ^^^ ((columns slow 0).1 ||| 0)).testBit
      (t%span slow)=localRule ((plan slow).clock (t+1)) ((plan slow).clock t) false
    rw [Nat.testBit_xor,Nat.testBit_or,rotate_at,←start,←start]
    simp [localRule,field]
  | d+2 =>
    change (rotate slow (columns slow (d+1)).1 ^^^
      ((columns slow (d+1)).1 ||| (columns slow d).1)).testBit (t%span slow)=_
    rw [Nat.testBit_xor,Nat.testBit_or,rotate_at,west,
      ← fields slow (d+1) (t+1),← fields slow (d+1) t,← fields slow d t]
    rfl

end Rule30.DoubleRelay.Bobbin.Track.PulseGap.Loop
