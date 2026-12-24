import Rule30.CouplerStripeSwitchRegisterLoad

/-! Each independent count positions one fixed packet. No
packet sees the contents or initial phase of the memory word. -/
namespace Rule30.WriteChain.Switch.Register
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Arrival (Program representative)

structure Race where
  invert : Nat
  whenTrue : Nat
  whenFalse : Nat
  hold : Nat

def place (w i : Nat) := 2^(w+3)*(i+1)

theorem up (w i j : Nat) (h : i<j) : place w i<place w j :=
  Nat.mul_lt_mul_of_pos_left (by omega) (Nat.pow_pos (by decide))

theorem fixed (w i j : Nat) : place w i=place w j ↔ i=j := by
  constructor
  · intro e
    have x := up w i j
    have y := up w j i
    omega
  intro e
  rw [e]

namespace Race

variable (r : Race) (w : Nat)

def program : Program := fun i =>
  if i=place w (4*r.invert) then some (representative (false,false),false)
  else if i=place w (4*r.whenTrue+1) then some (representative (false,true),false)
  else if i=place w (4*r.whenFalse+2) then some (representative (true,false),false)
  else if i=place w (4*r.hold+3) then some (representative (true,true),false)
  else none

def rank := min (min (4*r.invert) (4*r.whenTrue+1)) (min (4*r.whenFalse+2) (4*r.hold+3))

def code (i : Nat) := (decide (2≤i%4),decide (i%2=1))
def selected := code r.rank

theorem independent :
    r.program w (place w (4*r.invert))=some (representative (false,false),false) ∧
    r.program w (place w (4*r.whenTrue+1))=some (representative (false,true),false) ∧
    r.program w (place w (4*r.whenFalse+2))=some (representative (true,false),false) ∧
    r.program w (place w (4*r.hold+3))=some (representative (true,true),false) := by
  simp [program,fixed,
    show 4*r.whenTrue+1≠4*r.invert by omega,
    show 4*r.whenFalse+2≠4*r.invert by omega,
    show 4*r.whenFalse+2≠4*r.whenTrue+1 by omega,
    show 4*r.hold+3≠4*r.invert by omega,
    show 4*r.hold+3≠4*r.whenTrue+1 by omega,
    show 4*r.hold+3≠4*r.whenFalse+2 by omega]

theorem priority :
    r.selected=(if r.invert≤r.whenTrue ∧ r.invert≤r.whenFalse ∧ r.invert≤r.hold then (false,false)
      else if r.whenTrue≤r.whenFalse ∧ r.whenTrue≤r.hold then (false,true)
      else if r.whenFalse≤r.hold then (true,false) else (true,true)) := by
  unfold selected code rank
  split
  · rw [decide_eq_false (by omega),decide_eq_false (by omega)]
  split
  · rw [decide_eq_false (by omega),decide_eq_true (by omega)]
  split
  · rw [decide_eq_true (by omega),decide_eq_false (by omega)]
  rw [decide_eq_true (by omega),decide_eq_true (by omega)]

theorem comes : Comes (r.program w) (place w r.rank) r.selected := by
  refine ⟨Nat.mul_pos (Nat.pow_pos (by decide)) (by omega),⟨?_,?_⟩⟩
  · intro i l
    have q : ∀j,r.rank≤j → i<place w j := by
      intro j u
      rcases Nat.eq_or_lt_of_le u with e | b
      · rwa [←e]
      exact Nat.lt_trans l (up w _ _ b)
    have d := q (4*r.invert) (by unfold rank;omega)
    have e := q (4*r.whenTrue+1) (by unfold rank;omega)
    have f := q (4*r.whenFalse+2) (by unfold rank;omega)
    have g := q (4*r.hold+3) (by unfold rank;omega)
    rw [program,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  obtain ⟨d,e,f,g⟩ := r.independent w
  have z : r.rank=4*r.invert ∨ r.rank=4*r.whenTrue+1 ∨
      r.rank=4*r.whenFalse+2 ∨ r.rank=4*r.hold+3 := by unfold rank;omega
  unfold selected code
  rcases z with u|u|u|u
  · rw [u,d,decide_eq_false (by omega),decide_eq_false (by omega)]
  · rw [u,e,decide_eq_false (by omega),decide_eq_true (by omega)]
  · rw [u,f,decide_eq_true (by omega),decide_eq_false (by omega)]
  rw [u,g,decide_eq_true (by omega),decide_eq_true (by omega)]

end Race

end Rule30.WriteChain.Switch.Register
