import Rule30.WatchHeadCanalCascadeCode

/-! Each recorded hop ends at the first report. After the
recorded hops the usual packet continues to arbitrary distance. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Cascade
open Packet Plan.Packed

variable {x : Row} {b : Int} {hs : List Hop} {z : Nat}

theorem certify (q : Lower x b 11) (p : Has x (b+1) (need hs) z)
    (c : checkLine z hs=true) : Route x b hs := by
  induction hs generalizing x b z with
  | nil =>
    rw [Route]
    exact ⟨q,p.replace (wide _) c⟩
  | cons h hs ih =>
    rw [checkLine] at c
    split at c
    · contradiction
    rename_i w e
    rw [Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at c
    have r : Has x (b-41+1) 41 0xb43a3761b3 := by
      have f : ∀i : Fin 41,(0xb43a3761b3:Nat).testBit i.val=ground 11 (40-i.val) :=
        by decide +kernel
      intro i l
      rw [show b-41+1+↑i=b-↑(40-i:Nat) by omega,q]
      exact f ⟨_,l⟩
    rw [show b+1=b-41+1+↑(41:Nat) by omega] at p
    have prep : Has x (b-41+1) (h.ticks+need hs) (pre z) := by
      rw [need] at p
      exact fun i l => r.append p i (by omega)
    obtain ⟨v,k⟩ := scanned q.west prep e
    have a : Lower (run x h.ticks) (b-41) 11 := v.2.phase c.1.1.1
    rw [Route]
    refine ⟨v,⟨a.current,?_⟩,k.replace (wide hs) c.1.2,ih a k c.2⟩
    have g := k 0 (by have := wide hs;omega)
    rw [Int.natCast_zero,Int.add_zero] at g
    exact g.symm.trans c.1.1.2

theorem Route.further (r : Route x b hs) (j : Nat) :
    let t := total hs+129*j
    let d := b-41*↑(hs.length+j)
    First x d t ∧ Pulse (run x t) d := by
  dsimp only
  induction hs generalizing x b with
  | nil =>
    rw [Route] at r
    simpa [total] using r.arrival j
  | cons h hs ih =>
    rw [Route] at r
    obtain ⟨⟨a,dark⟩,p⟩ := ih r.2.2.2
    rw [total,List.length_cons,
      show b-41*↑(hs.length+1+j)=b-41-41*↑(hs.length+j) by omega,Nat.add_assoc,run_add]
    refine ⟨⟨?_,?_⟩,p⟩
    · rwa [run_add]
    intro i l
    by_cases v : i<h.ticks
    · exact r.1.dark _ _ v
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt v)
    rw [run_add]
    exact dark _ (by omega)

theorem Route.passage (r : Route x b hs) {j : Nat} {h : Hop} (l : hs[j]?=some h) :
    let t := total (hs.take (j+1))
    let d := b-41*↑(j+1:Nat)
    First x d t ∧ Has (run x t) (d+1) 16 h.word := by
  dsimp only
  induction hs generalizing j x b with
  | nil => simp at l
  | cons f fs ih =>
    rw [Route] at r
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at l
      subst h
      simpa [total] using And.intro (show First x (b-41) f.ticks from
        ⟨r.2.1,fun i v => (r.1.1 i v).2⟩) r.2.2.1
    | succ j =>
      obtain ⟨⟨a,dark⟩,p⟩ := ih r.2.2.2 (j:=j) l
      rw [List.take_succ_cons,total,
        show b-41*↑(j+1+1:Nat)=b-41-41*↑(j+1:Nat) by omega,run_add]
      refine ⟨⟨?_,?_⟩,p⟩
      · rwa [run_add]
      intro i e
      by_cases v : i<f.ticks
      · exact r.1.dark _ _ v
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt v)
      rw [run_add]
      exact dark _ (by omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Cascade
