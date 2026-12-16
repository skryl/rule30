import Rule30.QuickStopCadencePlaneTape

/-! The initial contacts, the exact physical alarm, and every return on all sixteen autonomous orbits. -/
namespace Rule30.Quick.Stop.Free.Port.Cadence.Plane

open Triplet (Word before ended)

theorem inputs (a b c d : Bool) :
    let x := board a b c d
    run x 3 31=true ∧ run x 3 84=a ∧ run x 30 30=b ∧
    run x 47 31=true ∧ run x 47 84=c ∧ run x 74 30=d ∧
    append (run x 30)=b ∧ append (run x 74)=d := by
  let x := board a b c d
  have h (k : Nat) (l : k<4) :=
    Independent.progress (load a b c d).extend.extend.extend (j:=k)
      (fun i e => fourth true b true d _ (by omega))
  have p (k : Nat) (l : k<4) :=
    (Independent.inspect (load a b c d).extend.extend.extend (j:=k)
      (fun i e => fourth true b true d _ (by omega))).2.2
  have u := (h 0 (by decide)).1
  have v := (h 1 (by decide)).1
  have w := (h 2 (by decide)).1
  have r := (h 3 (by decide)).1
  rw [Cadence.head,p _ (by decide),if_neg (by decide)] at u
  rw [Cadence.head,p _ (by decide),if_pos (by decide)] at v
  rw [Cadence.head,p _ (by decide),if_neg (by decide)] at w
  rw [Cadence.head,p _ (by decide),if_pos (by decide)] at r
  have kt := data a b c d
  refine ⟨u,kt.1,v,w.trans ?_,kt.2,r.trans ?_,(h 1 (by decide)).2.1.trans ?_,
    (h 3 (by decide)).2.1.trans ?_⟩
  all_goals cases b <;> cases d <;> rfl

theorem finish (a c : Bool) :
    (∀ t<120,run (board a false c false) t 3=idle t) ∧
    (∀ t,reports (board a false c false) t ↔ t=120) ∧
    ∀ t,120≤t → ∃ i,i<34 ∧
      run (board a false c false) (t+i) 3≠run (board a false c false) (t+i+11) 3 :=
  (load a false c false).alarm (k:=4) ⟨fourth true false true false,rfl⟩

theorem forever (a b c d : Bool) (u : b=true ∨ d=true) :
    (∀ t,run (board a b c d) t 3=idle t) ∧ ∀ t,¬reports (board a b c d) t :=
  (load a b c d).forever (never u true true)

theorem exact (a b c d : Bool) :
    (Halts CTS.next CTS.halted (start [a,b,c,d]) ↔ ∃ t,reports (board a b c d) t) ∧
    (∀ t,reports (board a b c d) t ↔ b=false ∧ d=false ∧ t=120) := by
  refine ⟨Iff.trans ?_ (load a b c d).report.symm,?_⟩
  · exact ⟨fun ⟨j,r⟩ => ⟨j,(equivalent a b c d j).1.mp r⟩,
      fun ⟨j,r⟩ => ⟨j,(equivalent a b c d j).1.mpr r⟩⟩
  intro t
  by_cases u : b=true ∨ d=true
  · exact iff_of_false ((forever a b c d u).2 t)
      (by rintro ⟨rfl,rfl,_⟩;simp at u)
  obtain ⟨rfl,rfl⟩ : b=false ∧ d=false :=
    ⟨Bool.eq_false_iff.mpr (fun e => u (Or.inl e)),
     Bool.eq_false_iff.mpr (fun e => u (Or.inr e))⟩
  simp [(finish a c).2.1 t]

theorem returning (a b c d : Bool) (u : b=true ∨ d=true) (k : Nat) :
    let y := contact a b c d (4+k)
    tape y=codeword (decide (k%2=1)) (b && d) ∧
    head y=decide (k%2=1) ∧ append y=decide (k%2=1) := by
  have m : before (start [a,b,c,d]) (4+k+1) := fun i _ e => never u a c ⟨i,e⟩
  have t := (readout (j:=4+k) (fun i e => m i (by omega))).1
  have q := progress m
  rw [recurring u] at t q
  refine ⟨t,q.1.trans (transition _ _).2.1,?_⟩
  dsimp only
  rw [q.2.1]
  cases decide (k%2=1) <;> cases b && d <;> rfl

end Rule30.Quick.Stop.Free.Port.Cadence.Plane
