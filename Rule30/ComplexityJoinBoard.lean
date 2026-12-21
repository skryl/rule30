import Rule30.ComplexityJoinFlow
import Rule30.BobbinLogicTailPrimeWeightProgram

/-! Full five-state transition tables on ordinary positive-projection rows. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan

namespace Field.Pair.Prime
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 18000
set_option exponentiation.threshold 2048
namespace SelectMap
open Rule30.Complexity.Positive (Pin)
open Five (Digit Map)
variable {α : Type}
open Switch (zero load_append load_early load_late)
open Finger (header)
def prepare (v : List Tile) := Rec.concat header 36
  (tape v (Repeat.unscan Switch.two zero))
def seed (v : List Tile) := Rec.concat (steps header 2) 36 (Switch.load v zero)
def board (v : List Tile) := RingScan.row (seed v)

theorem start (v : List Tile) :
    Future (prepare v) 36 (history.reverse++pattern 2) := by
  apply Race.Guard.agree (by decide) (Finger.start [])
  intro i l
  rw [prepare,Finger.prepare,Rec.concat,Rec.concat,if_pos l,if_pos l]

theorem ready (v : List Tile) :
    Mark (steps (prepare v) 12) 36 (pattern 2) ∧
    drop (steps (prepare v) 12) 36=tape v
      (fillTrace history (Repeat.unscan Switch.two zero)) := by
  obtain ⟨h,m⟩ := Live.split (start v)
  have t : trace (steps (prepare v) 12) 36 12=history := h
  refine ⟨⟨m⟩,?_⟩
  rw [Repeat.before,t,prepare,Rec.tail]
  exact Weight.waiting v _ 1

theorem warm (v : List Tile) : seed v=steps (prepare v) 2 := by
  have h : Future (prepare v) 36 Switch.two.reverse := by
    have e : history.reverse++pattern 2=Switch.two.reverse++((history.reverse++pattern 2).drop 2) := rfl
    have f := start v
    rw [e] at f
    have g := (Live.split f).1
    exact g
  have t : trace (steps (prepare v) 2) 36 2=Switch.two := h
  have d : drop (steps (prepare v) 2) 36=Switch.load v zero := by
    rw [Repeat.before,t,prepare,Rec.tail,Switch.shifted,Repeat.packed]
  funext i
  by_cases l : i<36
  · rw [seed,Rec.concat,if_pos l]
    exact Machine.Fixed.tickSame (n:=36) (by intro j hj;rw [prepare,Rec.concat,if_pos hj]) _ _ l
  have e := congrFun d (i-36)
  rw [drop,show 36+(i-36)=i by omega] at e
  rw [seed,Rec.concat,if_neg l,e]

def ticks (w : Script α) := 12+12*charge w
def site (w : Script α) : Int := ↑(ticks w)-↑(35+width w:Nat)

def wire (w : Script α) (z : Int) : Pin α :=
  if 0<z then .z
  else if (-z).toNat<36 then
    Rule30.Complexity.Uniform.literal (steps header 2 (-z).toNat)
  else position w ((-z).toNat-36)

theorem literal_wires (v : α → Bool) (w : Script α) (z : Int) :
    Rule30.Complexity.Positive.load v (wire w z)=board (layout v w) z := by
  rw [wire,board,RingScan.row]
  split
  · rfl
  rw [seed,Rec.concat]
  split
  · exact Rule30.Complexity.Uniform.value _ _
  exact projected _ _ _

theorem raw (v : α → Bool) (w : Script α) :
    Rule30.run (board (layout v w)) (ticks w) (site w) = decide (execute v w 2=2) := by
  obtain ⟨p,d⟩ := ready (layout v w)
  have h := ((panel v w 2).issue (by decide) p d).2
  rw [show 36+width w=35+width w+1 by omega] at h
  have e := Rule30.Complexity.Actions.tap h
  rw [←steps_add,←steps_add,show 12+(12*charge w+2)=2+ticks w by unfold ticks;omega,
    steps_add,←warm,←run_eq] at e
  simpa only [atTime,Cascade.frame,Int.zero_add,board,site] using e

theorem physical (v : α → Bool) (w : List (Branch α)) :
    Rule30.run (fun z => Rule30.Complexity.Positive.load v (wire (program w) z))
       (ticks (program w)) (site (program w)) = decide (run v w 2=2) := by
  simp only [literal_wires,raw,computes]

theorem blank (w : Script α) (z : Int) (h : z≤ -↑(36+width w:Nat) ∨ 0<z) :
    wire w z=.z := by
  rw [wire]
  split
  · rfl
  rw [if_neg (by omega)]
  suffices e : ∀(u : Script α) (i : Nat),width u≤i → position u i=.z by
    exact e w _ (by omega)
  intro u
  induction u with
  | nil => exact fun _ _ => rfl
  | cons a u ih =>
    obtain ⟨c,p⟩ := a
    intro i l
    rw [width] at l
    rw [position,if_neg (by omega)]
    apply ih
    omega

end SelectMap
end Field.Pair.Prime
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
