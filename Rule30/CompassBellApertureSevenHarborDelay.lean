import Rule30.CompassBellApertureSevenHarborWait

namespace Rule30.Watched.Control.Seven.Edge.Harbor

variable {x : Nat} {b : Bool}

private theorem afterInput (b : Bool) :
    accept b (high 8 (tick b (stripe 21))) ∧
    ∀ j : Fin 8, let r := coast (8-j.val) (rail 0)
                 r 2=false → r 1=false → r 0=true →
                   (high j.val (tick b (stripe 21))).testBit 2=false := by
  unfold accept
  cases b <;> decide +kernel

theorem activate (b : Bool) (h : Striped x 21) :
    Ready (run (build (backing b) x) 9) b ∧
      ∀ j<9, ¬detector.fires (run (build (backing b) x) j) := by
  have m : Match (tick b x) (tick b (stripe 21)) 20 := by
    apply Match.tick
    intro i u
    exact (h _ u).trans (striped 21 i u).symm
  have v (j : Nat) (u : j≤8) :
      run (build (backing b) x) (j+1)=build (coast (8-j) (rail 0)) (high j (tick b x)) := by
    rw [show j+1=1+j by omega,run_add,backing,run,run,
      Control.one _ _ _ (fun _ => h 0 (by decide)),roll _ _ _ _ u]
  obtain ⟨a,f⟩ := afterInput b
  constructor
  · rw [v 8 (by decide)]
    refine ⟨_,?_,rfl⟩
    rw [accept,(moveMatch (n:=12) 8 m).clip]
    exact a
  intro j u t
  cases j with
  | zero =>
    have d := (word _).mp t
    exact Bool.false_ne_true ((h 2 (by decide)).symm.trans d.2.2.2.2.2)
  | succ j =>
    rw [v _ (by omega),word] at t
    obtain ⟨l,k,q,_,_,z⟩ := t
    have r := f ⟨j,by omega⟩ l k q
    have g : Match (tick b x) (tick b (stripe 21)) (3+j) := fun i w => m i (by omega)
    exact Bool.false_ne_true (((moveMatch j g 2 (by decide)).trans r).symm.trans z)

theorem delayed (n : Nat) (b : Bool) :
    Ready (run (delay b n) (n+9)) b ∧
      ∀ j<n+9, ¬detector.fires (run (delay b n) j) := by
  obtain ⟨h,a,g⟩ := wait (r:=backing b) (striped (21+n))
  obtain ⟨q,t⟩ := activate b h
  rw [delay,run_add,a]
  refine ⟨q,?_⟩
  intro j u
  by_cases l : j<n
  · exact g _ l
  rw [show j=n+(j-n) by omega,run_add,a]
  exact t _ (by omega)

theorem allTimes (n : Nat) (b : Bool) (t : Nat) :
    detector.fires (run (delay b n) t) ↔
      ∃ k, t=n+9+due k ∧ Spring.expect Spring.swap b Spring.unedited k=true := by
  obtain ⟨q,g⟩ := delayed n b
  by_cases l : t<n+9
  · exact iff_of_false (g _ l) (by rintro ⟨k,e,_⟩;omega)
  have a := q.every (t-(n+9))
  rw [←run_add,show n+9+(t-(n+9))=t by omega] at a
  rw [a]
  apply exists_congr
  intro k
  rw [q.output]
  exact and_congr (by omega) Iff.rfl

theorem first (n : Nat) (b : Bool) :
    let t := n+(if b then 22 else 37)
    detector.fires (run (delay b n) t) ∧
      ∀ j<t, ¬detector.fires (run (delay b n) j) := by
  dsimp only
  rw [allTimes]
  constructor
  · cases b
    · exact ⟨1,by unfold due;simp,rfl⟩
    exact ⟨0,by unfold due;simp,rfl⟩
  intro j u v
  obtain ⟨k,e,z⟩ := (allTimes n b j).mp v
  unfold due at e
  cases b
  · rw [if_neg (by decide)] at u
    rw [show k=0 by omega] at z
    exact Bool.false_ne_true z
  rw [if_pos rfl] at u
  omega

end Rule30.Watched.Control.Seven.Edge.Harbor
