import Rule30.QuickStopFreeLookClock

/-! Check the same predicate on every sliding block of 34
rows. Its final row precedes the indicated break by 43 ticks.
The extra reading at 25 forecasts which launch will occur. -/
namespace Rule30.Quick.Stop.Free.Port.Look

def flag (x : Row) (t : Nat) := clock x t ∧ sign (run x t)=true

variable {x : Row} {k t : Nat}

theorem flag_at (a : Primed x) :
    flag x t ↔ ∃ j,3≤j ∧ t=11*j ∧ First (issued x) (j+1) := by
  constructor
  · rintro ⟨c,g⟩
    obtain ⟨v,p⟩ := sync a c
    have u := c.1
    refine ⟨t/11,by omega,by omega,(next a p (by omega)).mp ?_⟩
    rwa [show 11*(t/11)=t by omega]
  rintro ⟨j,l,rfl,f⟩
  have p (i : Nat) (r : i<j) := f.2 i (by omega)
  exact ⟨ready a l p,(next a p l).mpr f⟩

theorem alarm (a : Primed x) :
    flag x t ↔ 33≤t ∧ reports x (t+43) := by
  rw [flag_at a,a.exact.2.2.2]
  constructor
  · rintro ⟨j,l,rfl,f⟩
    have m := Lead.timing a f
    exact ⟨by omega,_,f,by omega⟩
  rintro ⟨l,k,f,e⟩
  have m := Lead.timing a f
  exact ⟨k-1,by omega,by omega,by rwa [Nat.sub_add_cancel (by omega : 1≤k)]⟩

theorem states (a : Primed x) (h : flag x t) :
    Primed (run x t) ∧ delay (run x t)=0 ∧
    operand (run x (t+11))=(if run x t 25 then 125 else 39) ∧
    (word (run x t)=271 ∨ word (run x t)=319) := by
  obtain ⟨m,l,rfl,f⟩ := (flag_at a).mp h
  have p (i : Nat) (r : i<m) := f.2 i (by omega)
  have u := f.2 m (by omega)
  simp only [issued,choice,decide_eq_false_iff_not] at u
  have e : delay (run x (11*m))=0 := Classical.byContradiction u
  refine ⟨a.visit p,e,?_,?_⟩
  · have v := accurate a f.2 l
    have z := launch f
    unfold choice at z
    rw [result,if_neg z,prediction,h.2,if_pos rfl,Nat.mul_succ] at v
    exact v.symm
  have b : Map.Wave.cold (operand (run x (11*m)))=true := by
    rcases Map.Wave.classify a p l with b|b
    · exact b.1
    have v : delay (run x (11*m))=2 := b.2.1
    omega
  have q : ∀ z : Fin 512,Map.Wave.cold (z.val%128)=true → forecast z.val≠0 →
      z.val=271 ∨ z.val=319 := by decide +kernel
  apply q ⟨_,small _⟩
  · dsimp;rw [low];exact b
  dsimp;rw [tell,prediction,h.2,if_pos rfl]
  split <;> decide

theorem late (a : Primed x) (g : reports x t) (l : 76≤t) :
    flag x (t-43) := (alarm a).mpr ⟨by omega,by rwa [Nat.sub_add_cancel (by omega : 43≤t)]⟩

end Rule30.Quick.Stop.Free.Port.Look
