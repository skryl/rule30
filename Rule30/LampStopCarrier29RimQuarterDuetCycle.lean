import Rule30.LampStopCarrier29RimQuarterDuet

/-! Four full periods increment or decrement the pair according to the old flag, and invert the flag. -/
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
set_option maxHeartbeats 110000000
set_option exponentiation.threshold 2048

namespace Adjust.Quarter.Duet

def rounds (s : State) (j : Nat) := if j%2=0 then s else cycle s

theorem involution (s : State) : cycle (cycle s)=s := by
  have c : ∀h : Bool,∀p : Fin 4,cycle (cycle ⟨h,p⟩)=⟨h,p⟩ := by decide +kernel
  exact c s.high s.pair

theorem rounds_step (s : State) (j : Nat) : rounds s (j+1)=cycle (rounds s j) := by
  unfold rounds
  by_cases h : j%2=0
  · rw [if_pos h,if_neg (by omega)]
  rw [if_neg h,involution,if_pos (by omega)]

def four := (List.range 464).map (fun i => beat (89+i))

theorem idle (s : State) : evolve (word 136 s) four=word 136 (cycle s) := by
  have c : ∀h : Bool, ∀p : Fin 4, evolve (word 136 ⟨h,p⟩) four=word 136 (cycle ⟨h,p⟩) := by
    decide +kernel
  exact c s.high s.pair

variable {x : Row} {n k j : Nat} {d : Bool} {s : State}

def date (d : Bool) (j : Nat) := base d+464*j

theorem advance (a : At x n 136 s) (h : Shows x n four) :
    At (frame x 464) n 136 (cycle s) := by
  have c := Data.run a h
  rw [idle,show four.length=464 by simp [four]] at c
  exact c

theorem calm (a : Report x n d k) (l : 4*(j+1)≤lag d k) :
    Shows (frame x (date d j)) n four := by
  intro i z
  have b : i<464 := by simpa [four] using z
  simp only [four,List.getElem_map,List.getElem_range]
  rw [Quad.Pulse.Beat.Toggle.trit,←Ruler.add]
  have g := a.silent (date d j+i) (by unfold departure date;omega)
  exact g.trans (beat_congr (by unfold date shift base;cases d <;> simp <;> omega))

theorem progress (a : Report x n d k) (h : At (frame x (base d)) n 136 s)
    (l : 4*j≤lag d k) :
    At (frame x (date d j)) n 136 (rounds s j) := by
  induction j with
  | zero => exact h
  | succ j ih =>
    have v := advance (ih (by omega)) (calm a l)
    rw [←Ruler.add,show date d j+464=date d (j+1) by unfold date;omega,
      ←rounds_step] at v
    exact v

theorem arriving (a : Report x n d k) (h : At (frame x (base d)) n 136 s)
    (l : lag d k=4*j) :
    At (frame x (departure d k)) n 136 (rounds s j) := by
  rw [show departure d k=date d j by unfold departure date;omega]
  exact progress a h (by omega)

end Adjust.Quarter.Duet
end Rule30.LampStop.Carrier29.Rim
