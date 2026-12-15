import Rule30.QuickStopCadenceInputsRead

/-! The four supports each allow all four outcomes of the two
selectors. A branch can halt or keep one or two pairs in circulation.
The actual site-3 detector remains unchanged. -/
namespace Rule30.Quick.Stop.Free.Port.Cadence.Independent

open Triplet (Word Cfg before ended)

theorem halted (a c : Bool) :
    (∀ t<120,run (board a false c false) t 3=idle t) ∧
    ∀ t,reports (board a false c false) t ↔ t=120 := by
  have e : ended (start [a,false,c,false]) 4 :=
    ⟨fourth _ _ _ _,by cases a <;> cases c <;> rfl⟩
  have q := (load a false c false).alarm e
  exact ⟨q.1,q.2.1⟩

theorem forever (a b c d : Bool) (u : b=true ∨ d=true) :
    (∀ t,run (board a b c d) t 3=idle t) ∧ ∀ t,¬reports (board a b c d) t :=
  (load a b c d).forever (never u a c)

theorem exact (a b c d : Bool) :
    (Halts CTS.next CTS.halted (start [a,b,c,d]) ↔
      ∃ t,reports (board a b c d) t) ∧
    (∀ t,reports (board a b c d) t ↔ b=false ∧ d=false ∧ t=120) := by
  refine ⟨(load a b c d).report.symm,?_⟩
  intro t
  by_cases u : b=true ∨ d=true
  · exact iff_of_false ((forever a b c d u).2 t)
      (by rintro ⟨rfl,rfl,_⟩;simp at u)
  obtain ⟨rfl,rfl⟩ : b=false ∧ d=false :=
    ⟨Bool.eq_false_iff.mpr (fun e => u (Or.inl e)),
     Bool.eq_false_iff.mpr (fun e => u (Or.inr e))⟩
  simp [(halted a c).2 t]

theorem returning (a b c d : Bool) (u : b=true ∨ d=true) (k : Nat) :
    let y := run (board a b c d) (atTime (4+k))
    tape y=codeword (decide (k%2=1)) (b && d) ∧
    head y=decide (k%2=1) ∧ append y=decide (k%2=1) := by
  have m : before (start [a,b,c,d]) (4+k+1) := fun i _ e => never u a c ⟨i,e⟩
  have t := (inspect (load a b c d) (j:=4+k) (fun i e => m i (by omega))).1
  have q := progress (load a b c d) (j:=4+k) m
  rw [recurring u] at t q
  refine ⟨t,q.1.trans (transition _ _).2.1,?_⟩
  dsimp only
  rw [q.2.1]
  cases decide (k%2=1) <;> cases b && d <;> rfl

theorem marker (a b c d : Bool) (u : b=true ∨ d=true) (k : Nat) :
    run (board a b c d) (atTime (9+k)) 27=(b && d) := by
  let w := [a,b,c,d]
  let x := board a b c d
  have h (j : Nat) : before (start w) j := fun i _ e => never u a c ⟨i,e⟩
  have z : Rel 0 (stateAt w (9+k)) (run x (22*(9+k))) := by
    rw [Nat.mul_add,run_add]
    have v := strip (load a b c d) (h 9)
    rw [Nat.add_comm 9 k]
    exact v.visit (k:=k) (fun j _ e => never u a c ⟨j+9,e⟩)
  have m := z.reconstruct
  rw [read,if_neg (mt z.empty.mp (h (9+k+1) _ (Nat.lt_succ_self _))),pace z.warm] at m
  rw [←(locate (load a b c d) (h (9+k))).1] at m
  have eq : stateAt w (9+k)=cyclicState (decide ((5+k)%2=1)) (b && d) := by
    rw [show 9+k=4+(5+k) by omega]
    exact recurring u a c _
  rw [eq,(transition _ _).2.2.1] at m
  have q (v j i : Bool) (e : codeword v i=codeword v j) : i=j := by
    cases v <;> cases j <;> cases i <;> first | rfl | contradiction
  exact q _ _ _ m

end Rule30.Quick.Stop.Free.Port.Cadence.Independent
