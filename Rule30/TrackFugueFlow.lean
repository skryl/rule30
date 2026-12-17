import Rule30.TrackFugueChecks

/-! Causal tests on every occupied tile of an unbounded ordinary
orbit. A test removes one high for one comparison only. No resulting
comparison state is used to define the orbit or the sampling sites. -/
namespace Rule30.TrackFugue
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
set_option Elab.async false

theorem fanout (u v : Word) (a : Bool) (k : Nat) (i : Fin 8) :
    let x := run (row u v a) (clock k)
    let z := base u.length (clock k)
    let b := hot a k
    let s := z+↑(hotX b i.val)
    x s=true ∧ ∀r∈script b i.val,
      let t := z+145+↑(contact r)
      run x 145 t=true ∧ run (alter x s) 145 t=false := by
  have h := produced a k i
  have r := during u v a k 0
  have s := during u v a k 145
  have l := (sockets (hot a k) i).1
  have d := onward (fixed u v a k 0) l 12 1 (by decide)
  dsimp only
  refine ⟨(r _ (Nat.lt_trans l (by decide))).symm.trans h.1,?_⟩
  intro e m
  have w := List.all_eq_true.mp h.2 e m
  simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true] at w
  constructor
  · rw [←run_add,show base u.length (clock k)+145=base u.length (clock k+145)
        by unfold base;omega]
    exact (s _ (Nat.lt_trans w.1.1 (by decide))).symm.trans w.1.2
  exact (d _ w.1.1).symm.trans (by simpa using w.2)

theorem feedback (u v : Word) (a : Bool) (k : Nat) (j : Fin 8) :
    let y := run (row u v a) (clock k+145)
    let z := base u.length (clock k+145)
    let b := hot a k
    let s := z+↑(port b j.val)
    y s=true ∧ ∃w : Bool,let t := z+809+↑(rail j.val w)
      run (alter y s) 809 t≠run y 809 t := by
  have h := consumed a k j
  have l := (emitted (hot a k) j).2.2.2.2.2
  have d := onward (fixed u v a k 145) l 67 5 (by decide)
  have f := during u v a k 954
  have q (w : Bool) :
      run (run (row u v a) (clock k+145)) 809 (base u.length (clock k+145)+809+↑(rail j.val w))=
      (frame a (phase k+954)).testBit (rail j.val w) := by
    rw [←run_add,show clock k+145+809=clock k+954 by omega,
      show base u.length (clock k+145)+809=base u.length (clock k+954) by unfold base;omega]
    exact (f _ (Nat.lt_trans ((sockets (hot a k) j).2.2 w).1 (by decide))).symm
  refine ⟨((during u v a k 145) _ (Nat.lt_trans l (by decide))).symm.trans h.1,?_⟩
  rcases h.2 with e|e
  · exact ⟨false,fun h => e ((d _ ((sockets (hot a k) j).2.2 false).1).trans (h.trans (q false)))⟩
  exact ⟨true,fun h => e ((d _ ((sockets (hot a k) j).2.2 true).1).trans (h.trans (q true)))⟩

theorem chain (u v : Word) (a : Bool) (k : Nat) (j : Fin 8) :
    let x := run (row u v a) (clock k)
    let y := run x 145
    let z := base u.length (clock k)
    let b := hot a k
    let r := record b j.val
    let s := z+↑(hotX b r.owner)
    let t := z+145+↑(contact r)
    r.owner%2=1 ∧ r.label=digit (!b) j.val ∧
    x s=true ∧ y t=true ∧ run (alter x s) 145 t=false ∧
    ∃w : Bool,let p := z+954+↑(rail j.val w)
      run (alter y t) 809 p≠run y 809 p := by
  have h := emitted (hot a k) j
  have a1 := fanout u v a k ⟨_,h.1⟩
  have a2 := a1.2 _ h.2.2.1
  have a3 := feedback u v a k j
  dsimp only at a3
  rw [show base u.length (clock k+145)=base u.length (clock k)+145 by unfold base;omega,
      show base u.length (clock k)+145+809=base u.length (clock k)+954 by omega,
      run_add] at a3
  exact ⟨h.2.1,h.2.2.2.2.1,a1.1,a2.1,a2.2,a3.2⟩

end Rule30.TrackFugue
