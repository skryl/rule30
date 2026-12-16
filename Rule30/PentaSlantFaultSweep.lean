import Rule30.PentaSlantFaultPulse

/-! Deleting just the second left high from two equally long
alternating runs breaks the relation between run length and
phase. Subsequent full sweeps of the generated tape then drain. -/
namespace Rule30.Penta.Slant
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

theorem repeatShift (x : Bool) (n : Nat) :
    Flow true (runs x n n) true (runs (!x) (kept x n) (kept x n)) := by
  let y := opposite x n
  have h := (runFlow true x n).join (runFlow (endPhase true x n) y n)
  have e : kept y n=kept x n ∧ skipped y n=skipped x n := by
    unfold y opposite kept skipped
    cases x <;> by_cases d : n%2=1 <;> simp [phase,d] <;> omega
  have p : endPhase (endPhase true x n) y n=true := by
    rw [endPhase,endPhase,e.2]
    cases phase (skipped x n) <;> rfl
  have f : (y ^^ endPhase true x n)=opposite (!x) (kept x n) := by
    have total : skipped x n+kept x n=n := by
      unfold skipped kept;cases x <;> simp <;> omega
    have z : phase n=(phase (skipped x n) ^^ phase (kept x n)) := by
      by_cases a : skipped x n%2=1 <;> by_cases b : kept x n%2=1 <;> simp [phase,a,b] <;> omega
    have law (a b c : Bool) : (((!a) ^^ (b ^^ c)) ^^ (true ^^ b))=((!(!a)) ^^ c) := by
      decide +revert
    rw [show y=((!x) ^^ phase n) by rfl,z,endPhase,opposite]
    exact law ..
  rw [e.1,p,f,Bool.xor_true] at h
  exact h

theorem extinct {w : Word} (k : Nat) (x : Bool) (n : Nat)
    (h : Present w k true (runs x n n)) : drains w := by
  cases n with
  | zero => exact h.stop
  | succ n =>
    have g := h.next (repeatShift x (n+1))
    have f := g.next (repeatShift (!x) (kept x (n+1)))
    exact extinct _ _ _ f
termination_by n
decreasing_by unfold kept;cases x <;> simp <;> omega

theorem foldA (n : Nat) :
    Flow false (false::runs false n (n+2)) true
      (false::runs false ((n+1)/2) ((n+1)/2+1)) := by
  have h := move false n (n+2)
  have p : phase (n+(n+2))=false := decide_eq_false (by omega)
  have g : first false n (n+2)=false := by rw [first,p];rfl
  have l : left false n=(n+1)/2 := rfl
  have r : right false n (n+2)=(n+1)/2+1 := by
    by_cases z : n%2=1 <;> simp [right,opposite,phase,kept,z] <;> omega
  rw [p,g,l,r,show phase ((n+1)/2+((n+1)/2+1))=true by exact decide_eq_true (by omega)] at h
  exact (Flow.low false).join h

theorem foldB (n : Nat) :
    Flow true (false::runs false n (n+1)) false
      (true::runs true ((n+1)/2) ((n+1)/2)) := by
  have h := move false n (n+1)
  have p : phase (n+(n+1))=true := decide_eq_true (by omega)
  have g : first false n (n+1)=true := by rw [first,p];rfl
  have l : left false n=(n+1)/2 := rfl
  have r : right false n (n+1)=(n+1)/2 := by
    by_cases z : n%2=1 <;> simp [right,opposite,phase,kept,z] <;> omega
  rw [p,g,l,r,show phase ((n+1)/2+(n+1)/2)=false by exact decide_eq_false (by omega)] at h
  exact (Flow.low true).join h

theorem foldC (n : Nat) :
    Flow false (true::runs true n n) true (runs false (kept true n) (kept true n)) :=
  (Flow.high false).join (repeatShift true n)

theorem gone {w : Word} (k n : Nat)
    (h : Present w k false (false::runs false n (n+2))) : drains w :=
  extinct _ _ _ (((h.next (foldA _)).next (foldB _)).next (foldC _))

end Rule30.Penta.Slant
