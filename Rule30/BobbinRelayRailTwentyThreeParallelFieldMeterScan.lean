import Rule30.BobbinRelayRailTwentyThreeParallelFieldMeterRun

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
A reader can recover the pulse count without evaluating the
arithmetic circuit. Starting at the reference sample, the first
high spaced twelve ticks apart gives the current distance.
-/

namespace Field.Meter
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable (a b : Bits) (f : Program) (c : Bool)

def scanPin (x : Row) (j r : Nat) :=
  Rule30.run x (540*j+(12*r+9)) (-7-260*↑j+12*↑r)

theorem distance_bound (j : Nat) : value a b f c j≤j := by
  induction j with
  | zero => exact Nat.le_refl _
  | succ j ih =>
    rw [value]
    cases f j <;> cases out c a b j <;> simp [update] <;> omega

theorem scan (j : Nat) (h : Safe a b f c j) (r : Nat) (l : r≤value a b f c j) :
    scanPin (row (tape a b f c)) j r=true ↔ r=value a b f c j := by
  obtain ⟨z,e⟩ := Nat.exists_eq_add_of_le l
  obtain ⟨p,d⟩ := position a b f c j h
  rw [e] at p
  have t := p.pulses.split.1.stock d (steady _ _ _ _)
  have g := zeroAt p.delay (t.trans (unpack _ _ _ _))
  rw [←steps_add,←steps_add,←run_eq] at g
  simp only [atTime,Cascade.frame,Int.zero_add] at g
  rw [scanPin,show (-7:Int)-260*↑j+12*↑r=↑(540*j+(12*r+9):Nat)-↑(16+800*j:Nat) by omega,
    g,beq_iff_eq,e]
  omega

theorem decoded (j : Nat) (h : Safe a b f c j) :
    let x := row (tape a b f c)
    ∃r≤j, (∀t<r,scanPin x j t=false) ∧ scanPin x j r=true ∧
      r=value a b f c j ∧ data x j r=out c a b j ∧ bit x j r=carries c a b j := by
  refine ⟨_,distance_bound a b f c j,?_,(scan _ _ _ _ _ h _ (Nat.le_refl _)).mpr rfl,
    rfl,read _ _ _ _ _ h⟩
  intro t l
  exact Bool.eq_false_iff.mpr (fun v => by
    have e := (scan _ _ _ _ _ h _ (Nat.le_of_lt l)).mp v
    omega)

end Field.Meter

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
