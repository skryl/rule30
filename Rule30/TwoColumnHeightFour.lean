import Rule30.TwoColumnHeightProject

/-!
Every halting table missing any increment or test instruction satisfies
the time bound. With four labels at least one of the four is missing
on every halting program.
-/
namespace Rule30.Two.Column.Path.Height
open Reach
open Ray (Table State Label)
open Route (swapped exchange)
variable {m : Nat} {p : Table m} {s : State m} {h b : Nat}

theorem mirror (a : First.atStep p s h) :
    First.atStep (swapped p) (exchange s) h := by
  have v (i : Nat) :
      stopped (swapped p) (stateAt (swapped p) (exchange s) i) ↔ stopped p (stateAt p s i) := by
    rw [Route.swapped_run]
    cases e : p (stateAt p s i).pc <;> simp [stopped,swapped,exchange,e]
  exact ⟨(v _).mpr a.1,fun i l u => a.2 i l ((v _).mp u)⟩

theorem late (a : First.atStep p s h) (v : covers s b) (e : stages m b≤h) :
    ¬simple p ∧ ¬simple (swapped p) :=
  ⟨fun u => Nat.not_lt_of_ge e (early u v a),
    fun u => Nat.not_lt_of_ge e (early u ⟨v.2,v.1⟩ (mirror a))⟩

theorem required (u : ¬simple p) : (∃ q i, p q=.incY i) ∧ (∃ q i j, p q=.decY i j) := by
  constructor
  · apply Classical.byContradiction
    intro a
    exact u (Or.inl (fun q i g => a ⟨q,i,g⟩))
  apply Classical.byContradiction
  intro a
  exact u (Or.inr (fun q i j g => a ⟨q,i,j,g⟩))

theorem many (a : First.atStep p s h) (v : covers s b) (e : stages m b≤h) :
    5≤m+1 := by
  obtain ⟨u,t⟩ := late a v e
  obtain ⟨⟨i,_,g⟩,⟨j,_,_,d⟩⟩ := required u
  obtain ⟨⟨k,x,f⟩,⟨l,y,w,r⟩⟩ := required t
  have f0 : p k=.incX x := by
    cases z : p k <;> simp [swapped,z] at f <;> simp [f]
  have r0 : p l=.decX y w := by
    cases z : p l <;> simp [swapped,z] at r <;> simp [r]
  let b0 := (stateAt p s h).pc
  have h0 : p b0=.halt := a.1
  have z : [i,j,k,l,b0].Nodup := by
    have no : ([i,j,k,l,b0].map p).Nodup := by simp [g,d,f0,r0,h0]
    exact List.Pairwise.of_map p (fun _ _ h l => h (congrArg p l)) no
  have z0 := Pool.length_le (t:=Paths.labels m) z (fun q _ => Pool.label_mem q)
  simpa [Paths.labels] using z0

theorem cutoff (q : Label m) (b : Nat) (v : m+1≤4) : complete q b (stages m b) := by
  intro _ _ _ c h a
  apply Nat.lt_of_not_ge
  intro e
  have := many a c e
  omega

theorem four (q : Label 3) (b : Nat) : complete q b (40*b) := by
  have l := cutoff q b (by decide)
  rw [show stages 3 b=40*b by unfold stages;omega] at l
  exact l

end Rule30.Two.Column.Path.Height
