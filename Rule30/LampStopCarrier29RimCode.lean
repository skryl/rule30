import Rule30.LampStopCarrier29RimLook

/-! The first marker is a spatial code of the count. With two copies per digit, a
fixed finite table on its position and the received bit recovers the count modulo 70. -/
namespace Rule30.LampStop.Carrier29.Rim
open RingScan Carry
open Ruler (frame)
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel
open Grid.Revisit.Visit
open Quad.Pulse.Beat.Toggle (trit Shows)
open Quad.Pulse.Beat.Toggle.Meet

set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 2048

def copies (k : Nat) (w : List Bool) := (List.replicate k w).flatten

theorem width (k : Nat) (w : List Bool) : (copies k w).length=k*w.length := by
  induction k with
  | zero => simp [copies]
  | succ k ih =>
    rw [copies,List.replicate_succ,List.flatten_cons,List.length_append,
      ←copies,ih,Nat.succ_mul,Nat.add_comm]

theorem tally (k : Nat) (w : List Bool) : (copies k w).count true=k*w.count true := by
  induction k with
  | zero => simp [copies]
  | succ k ih =>
    rw [copies,List.replicate_succ,List.flatten_cons,List.count_append,
      ←copies,ih,Nat.succ_mul,Nat.add_comm]

theorem timeLaw (w : List Bool) :
    arrival w=3892+488*w.length+58*(w.count true/2) := by
  unfold arrival first base
  rw [size]
  omega

theorem phaseLaw (w : List Bool) :
    position w=(26+2*w.length+12*(w.count true/2))%70 := by
  have h := timeLaw w
  unfold position sector
  omega

theorem signLaw (w : List Bool) :
    odd (sector w) = (!(odd (w.count true/2) ^^ odd (position w/2))) := by
  have h := timeLaw w
  have e := atEdge w
  unfold reportAt at e
  unfold odd
  rw [Bool.eq_iff_iff,show ∀x y : Bool,(!(x ^^ y))=true ↔ (x=true ↔ y=true) by decide,
      decide_eq_true_eq,decide_eq_true_eq,decide_eq_true_eq]
  omega

theorem payload (w : List Bool) :
    run (anchored true w) (reportAt w) (-↑(position w)) =
      (odd (w.count true) ^^ odd (w.count true/2) ^^ odd (position w/2)) := by
  rw [(firstReport w).2,signLaw]
  cases odd (w.count true) <;> cases odd (w.count true/2) <;>
    cases odd (position w/2) <;> rfl

/-- No timing input. `n` is the input width modulo 35. -/
def decode (n d : Nat) (r : Bool) :=
  (3*d+27+58*n+35*(decide (r=odd (d/2))).toNat)%70

theorem result {w : List Bool} {n k : Nat} (l : w.length%35=(2*n)%35)
    (c : w.count true=2*k) :
    decode (n%35) (position w) (run (anchored true w) (reportAt w) (-↑(position w)))=k%70 := by
  have p := phaseLaw w
  have f : odd (w.count true)=false := by simp [odd,c,show 2*k%2=0 by omega]
  rw [payload,f,Bool.false_xor,show w.count true/2=k by omega]
  unfold decode
  rw [c,show 2*k/2=k by omega] at p
  by_cases h : k%2=1
  · have g : odd k=true := decide_eq_true h
    rw [g,Bool.true_xor,decide_eq_false (by cases odd (position w/2) <;> decide)]
    simp only [Bool.toNat_false]
    omega
  have g : odd k=false := decide_eq_false h
  rw [g,Bool.false_xor,decide_eq_true rfl]
  simp only [Bool.toNat_true]
  omega

theorem doubleRead (w : List Bool) :
    let v := copies 2 w
    decode (w.length%35) (position v) (run (anchored true v) (reportAt v) (-↑(position v)))=
      w.count true%70 :=
  result (congrArg (·%35) (width 2 w)) (tally 2 w)

end Rule30.LampStop.Carrier29.Rim
