import Rule30.PentaPitchWireCell

/-! The one-bit held representation is exact, including simultaneous
releases elsewhere and arbitrary incoming data on every source block. -/
namespace Rule30.Penta.Pitch.Wire.Train
set_option Elab.async false

variable {D N t : Nat} {mask : Bits} {x : Film} {s : State}
    (d : 3≤D) (h : 1≤N) (u : Correct D N mask x t s)
include d h u

theorem exit (j : Nat) :
    departure mask (x t) s j=wire D N mask x (t+1) (index D N j-1) := by
  rw [wire,relay,show index D N j-1+1=index D N j by omega,probe d,
    departure,u.color,u.lead]
  have f : (s.hold j && paint (21*D) t 0 (pin j))=wire D N mask x t (index D N j) := by
    apply Bool.eq_iff_iff.mpr
    rw [Bool.and_eq_true,u.hold,release d h];rfl
  rw [f]

theorem update (j : Nat) :
    (step (delay D N) mask (x t) s).hold j=true ↔ waiting D N mask x (t+1) j := by
  simp only [step,Bool.or_eq_true,Bool.and_eq_true,u.hold,u.color,u.east,held d h,
    gate,Bool.not_eq_true]
  simp;rfl

theorem move (j : Nat) (i : Fin 17) :
    (step (delay D N) mask (x t) s).east j i=
      wire D N mask x (t+1) (flight D N j i.val) := by
  cases i with
  | mk i b =>
    cases i with
    | zero => exact exit d h u (j+1)
    | succ i =>
      simp only [step,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel,u.east]
      exact (shift d mask x N t j i (by omega)).symm

theorem mirror (n : Int) (b : n<↑(delay D N)) :
    (step (delay D N) mask (x t) s).back n=wire D N mask x (t+1) n := by
  simp only [step]
  by_cases e : n+1<↑(delay D N)
  · have a : ¬tap D N (n+1) := by unfold tap;omega
    rw [if_pos e,u.back _ e,wire,relay];simp [inject,a]
  rw [if_neg e,show n+1=↑(delay D N) by omega,decide_eq_true (Eq.refl _),Bool.true_and,exit d h u]
  rw [show index D N 0-1=n by unfold index;rw [Nat.mul_zero];omega]

theorem transfer : Correct D N mask x (t+1) (step (delay D N) mask (x t) s) := by
  refine ⟨?_,?_,update d h u,move d h u,mirror d h u⟩
  · simp only [step,u.color,moves]
  simp only [step,u.lead,moves]

omit u in
theorem exact (mask : Bits) (x : Film) (t : Nat) :
    Correct D N mask x t (state D N mask x t) := by
  induction t with
  | zero => exact start _ _ _ _
  | succ t ih => exact transfer d h ih

end Rule30.Penta.Pitch.Wire.Train
