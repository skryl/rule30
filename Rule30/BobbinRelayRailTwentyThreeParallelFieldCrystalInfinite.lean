import Rule30.BobbinRelayRailTwentyThreeParallelFieldCrystalBoard

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
Leaving the common backgrounds intact gives the all-high
stationary trace on the same 984-tick sampling clock.
-/

namespace Field.Crystal
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r l m w j : Nat} {u v z a b : Trace}
open Rule30.Grid.Revisit.Visit
open Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle (Shows)
open Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.Meet

variable {y : Row} {b : Bool}
open Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat
open Rule30.Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle (trit)

private theorem wind (t : Nat) :
    trit (aligned background) 2 t=Dispatch.wire t := by
  let z : Row := fun i => background (i+177)
  have h : Three.East z 4 := by
    intro j l
    change background (j+177)=_
    rw [background,if_neg (by omega),show j+177-177=j by omega]
  have q := (h.stays t).input
  have a (j : Int) : frame (aligned background) t j=frame z t (j+2) := by
    unfold Ruler.frame aligned z
    rw [relocate,relocate,show j+↑t+179=j+2+↑t+177 by omega]
  rw [Toggle.trit,a,a,show (2-↑(2:Nat)+2:Int)=2 by omega,show (1-↑(2:Nat)+2:Int)=1 by omega,
    q,show Dispatch.wire (8+(4+t))=Dispatch.wire t by unfold Dispatch.wire;congr 1;omega]

private theorem strips (k : Nat) : Shows (aligned background) 2 (Toggle.strip k).reverse := by
  induction k with
  | zero =>
    intro t l
    exact False.elim (Nat.not_lt_zero _ l)
  | succ k ih =>
    rw [Toggle.historyStep,List.reverse_cons]
    intro t l
    by_cases g : t<(Toggle.strip k).reverse.length
    · rw [List.getElem_append_left g];exact ih t g
    have sz : (Toggle.strip k).reverse.length=k := by
      clear ih l g
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Toggle.historyStep,List.reverse_cons,List.length_append,ih]
        rfl
    rw [List.getElem_append_right (by omega)]
    rw [List.length_append,sz,List.length_singleton] at l
    rw [wind]
    have p : t=k := by omega
    subst t
    simp [sz]

theorem forever (k : Nat) : Shows (aligned background) 2 (stack k).reverse := by
  rw [←Toggle.multiple]
  exact strips _

theorem safe (j : Nat) : Rule30.run background (539+984*j) 0=true := by
  have e := silent (n:=2) (by decide) forever (followingSide (fun _ _ => rfl)) j
  unfold aligned at e
  rw [relocate] at e
  exact e

theorem first (m : Nat) :
    (∀j<m,Rule30.run (board (7*m) true) (539+984*j) 0=true) ∧
    Rule30.run (board (7*m) true) (539+984*m) 0=false := by
  constructor
  · intro j l
    rw [timer true (Nat.le_of_lt l),decide_eq_true l,Bool.or_true]
  · rw [timer true (Nat.le_refl _),decide_eq_false (Nat.lt_irrefl m)];rfl

end Field.Crystal

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
