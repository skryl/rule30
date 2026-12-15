import Rule30.QuickStopFreeTrace

/-! All sites strictly west of zero keep the installed field.
Every one omits the six consecutive highs read at zero. -/
namespace Rule30.Quick.Stop.Free.Trace

variable {x : Row} {t : Nat}

private theorem hide (a : Armed x) (t : Nat) :
    ((field t 1).1 || run x t 0)=((field t 1).1 || (field t 0).1) := by
  by_cases h : pulse x t
  · have g : (field t 1).1=true := by rw [field,phase h];decide
    rw [g,Bool.true_or,Bool.true_or]
  rw [normal a h]
  rfl

theorem west (a : Armed x) (t i : Nat) : run x t (-↑(i+1:Nat))=(field t (i+1)).1 := by
  induction t generalizing i with
  | zero => exact a.1 (i+1)
  | succ t ih =>
    have u : ((field t (i+1)).1 || run x t (-↑i))=
        ((field t (i+1)).1 || (field t (i+1)).2) := by
      cases i with
      | zero => exact hide a t
      | succ i => rw [ih];rfl
    rw [run,step,show -(↑(i+1:Nat):Int)-1= -↑(i+1+1:Nat) by omega,
      show -(↑(i+1:Nat):Int)+1= -↑i by omega,ih,ih,backward t (i+1)]
    rw [Decade.push,localRule,u,localRule,Bool.xor_assoc,Bool.xor_self,Bool.xor_false]

set_option maxRecDepth 5000
set_option maxHeartbeats 5000000

private theorem small : ∀ j : Fin 147, ∀ s : Fin 11, ¬∀ r : Fin 6,
    (field (s.val+r.val) (j.val+1)).1=true := by
  decide +kernel

theorem omitted (a : Armed x) (t i : Nat) :
    ¬∀ r<6,run x (t+r) (-↑(i+1:Nat))=true := by
  intro g
  by_cases h : i<147
  · apply small ⟨i,h⟩ ⟨t%11,by omega⟩
    intro r
    have m := g r.val r.isLt
    rw [west a,field,show (t+r.val)%11=(t%11+r.val)%11 by omega] at m
    exact m
  apply omitted a t (i-143)
  intro r l
  have m := g r l
  rw [west a,field] at m ⊢
  rw [show i+1=(i-147)+143+5 by omega,spatial,
    show i-147+5=i-143+1 by omega] at m
  exact m
termination_by i

theorem six (a : Armed x) (t : Nat) :
    ∃ u,u≤9 ∧ ∀ r<6,run x (t+u+r) 0=true := by
  let u := if t%11≤6 then 6-t%11 else if t%11=7 then 0 else 17-t%11
  have v : (t+u)%11=6 ∨ (t+u)%11=7 := by unfold u;split;omega;split <;> omega
  refine ⟨u,by unfold u;split;omega;split <;> omega,fun r l => high a ?_⟩
  have q : ∀ s : Fin 11, s.val=6 ∨ s.val=7 → ∀ i : Fin 6,
      beat (s.val+i.val)=true := by decide +kernel
  rw [beat,show (t+u+r)%11=((t+u)%11+r)%11 by omega]
  exact q ⟨_,by omega⟩ v ⟨r,l⟩

end Rule30.Quick.Stop.Free.Trace
