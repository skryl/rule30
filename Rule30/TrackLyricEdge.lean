import Rule30.Basic

/-! A four-cell clock travelling with the rightmost one. Only a finite
suffix and a blank east are required. The western half is arbitrary. -/
namespace Rule30.TrackLyric.Edge

set_option Elab.async false

def Start (x : Row) (b : Int) :=
  x b=false ∧ x (b+1)=false ∧ x (b+2)=false ∧ x (b+3)=true ∧
    ∀j,b+3<j → x j=false

def atPhase (x : Row) (b : Int) (t : Nat) :=
  x b=decide (2≤t%4) ∧ x (b+1)=decide (t%2=1) ∧
    x (b+2)=decide (t%2=1) ∧ x (b+3)=true ∧ ∀j,b+3<j → x j=false

theorem next {x : Row} {b : Int} {t : Nat} (h : atPhase x b t) :
    atPhase (step x) (b+1) (t+1) := by
  obtain ⟨a,c,d,e,f⟩ := h
  have bit : localRule (decide (2≤t%4)) (decide (t%2=1)) (decide (t%2=1)) =
      decide (2≤(t+1)%4) := by
    apply Bool.eq_iff_iff.mpr
    simp [localRule]
    omega
  have flip : (!decide (t%2=1))=decide ((t+1)%2=1) := by
    by_cases v : t%2=1
    · simp [v,show (t+1)%2≠1 by omega]
    simp [v,show (t+1)%2=1 by omega]
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [step,show b+1-1=b by omega,show b+1+1=b+2 by omega,a,c,d,bit]
  · rw [show b+1+1=b+2 by omega,step,show b+2-1=b+1 by omega,
      show b+2+1=b+3 by omega,c,d,e]
    simpa [localRule] using flip
  · rw [show b+1+2=b+3 by omega,step,show b+3-1=b+2 by omega,d,e]
    simpa [localRule] using flip
  · rw [step,show b+1+3-1=b+3 by omega,e,f _ (by omega),f _ (by omega)]
    rfl
  intro j g
  rw [step,f _ (by omega),f _ (by omega),f _ (by omega)]
  rfl

theorem runs {x : Row} {b : Int} (h : Start x b) (t : Nat) :
    atPhase (run x t) (b+t) t := by
  induction t with
  | zero => rw [Int.natCast_zero,Int.add_zero];exact h
  | succ t ih =>
    rw [Int.natCast_succ,←Int.add_assoc]
    exact next ih

theorem tap {x : Row} {b : Int} (h : Start x b) (t : Nat) :
    run x t (b+t)=decide (2≤t%4) := (runs h t).1

end Rule30.TrackLyric.Edge
