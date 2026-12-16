import Rule30.QueueDialBatonArrival

/-! Identify every on wire as an actual Rule 30 cell inside the emitting visit. -/
namespace Rule30.Penta.Dial.Baton
open Rule30.Two.Feedback
open Five (Live Held packet act eval)
open Five.Dwell (profile)
open HiddenTile.Ivy.Fifo (Word)
open Print (stepBy pulse)
open Rail (Slot Frame Pair dual)
open Cord (Ready)
set_option maxRecDepth 5200
set_option maxHeartbeats 260000
set_option Elab.async false
variable {x y : Row} {s r a : Digit} {b : Bool} {u v w : Word} {P A B : Tape}

def birth : Nat → Nat
  | 0 => 8
  | 1 => 49
  | 2 => 98
  | k+3 => 147+41*k

def sendBlock (P : Tape) (j i : Nat) (d : Digit) := start P j+(birth i+5*d.val)

theorem inside (P : Tape) (j i : Nat) (d : Digit) (l : i<count P) :
    start P j≤sendBlock P j i d ∧ sendBlock P j i d<start P (j+1) := by
  have z := d.isLt
  unfold count at l
  unfold sendBlock start Rail.width
  rw [Nat.mul_succ]
  cases i with
  | zero => rw [birth];omega
  | succ i =>
    cases i with
    | zero => rw [birth];omega
    | succ i => cases i <;> rw [birth] <;> omega

private theorem payload (x : Row) (m k : Nat) (l : k<m) :
    (Rail.capture x m)[k]?=some (Rail.band x (8+41*k)) := by
  induction m generalizing x k with
  | zero => omega
  | succ m ih =>
    cases k with
    | zero => rfl
    | succ k =>
      rw [Rail.capture,List.getElem?_cons_succ,ih _ _ (by omega),←Rail.band_add,
        show 41+(8+41*k)=8+41*(k+1) by omega]

theorem block (P : Tape) (x : Row) (i : Nat) (l : i<count P) :
    (Rail.output P x)[i]?=some (Rail.band x (birth i)) := by
  unfold count at l
  cases i with
  | zero => rfl
  | succ i =>
    cases i with
    | zero => rw [Rail.output,birth,show 49=41+8 from rfl,Rail.band_add];rfl
    | succ i =>
      cases i with
      | zero =>
        simp only [Rail.output,List.getElem?_cons_succ,List.getElem?_cons_zero,birth,←Print.split,←Rail.band_add]
      | succ k =>
        simp only [Rail.output,List.getElem?_cons_succ,birth,payload _ _ _ (by omega : k<P.length),
          ←Print.split,←Rail.band_add]
        rw [show 41+41+8+41+8+(8+41*k)=147+41*k by omega]

theorem chosen (x : Row) (u : Nat) (d : Digit) :
    Rail.pair (Rail.band x u) d.val=Rail.tap x (u+5*d.val) := by
  have l := d.isLt
  have f : d.val=0 ∨ d.val=1 ∨ d.val=2 ∨ d.val=3 ∨ d.val=4 := by omega
  rcases f with a|a|a|a|a <;> rw [a] <;> rfl

theorem transmit (P A B : Tape) (z : Digit) (i : Nat)
    (g : (produced P A z)[i]?=some (some r)) (d : Digit) :
    late (Cord.seed P (A++z::B)) (sendBlock P A.length i d)=dual (decide (r=d)) := by
  have l := (active _ _ _ g).1
  have h := emitted P A B z
  have f := congrArg (fun v : List Frame => v[i]?) h
  simp only [written,block _ _ i l,List.getElem?_map,g] at f
  have e := Option.some.inj f
  rw [←physical,sendBlock,Rail.add]
  change Rail.tap (row P (A++z::B) A.length) (birth i+5*d.val)=_
  rw [←chosen,e,Rail.data]
  simp only [Rail.held,Option.some.injEq]

end Rule30.Penta.Dial.Baton
