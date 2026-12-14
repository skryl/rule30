import Rule30.Quad.CarryBand

/-!
A shared copy of the ordinary cells 2 through 17 at one tick is
sufficient to preserve a differing read through the next visit.
The actual mask and time depend only on the two ordinary reads.
-/
namespace Rule30.Quad.Carry
open Compact (AtRead processor)
open Station (Ready)
open Parity.Choice (toggle Pair)
open Fresh (assign)

def restore3 (x y : Row) : Row := fun j => if 2≤j ∧ j≤17 ∧ j≠3 then x j else y j
def restore4 (x y : Row) : Row := fun j => if 2≤j ∧ j≤13 then x j else y j

variable {x y : Row} {b : Bool}

theorem restore3_below (p : Ready x processor true) (q : Ready y processor false) :
    below (restore3 (run x 3) (run y 3)) (toggle (run x 3) 3) 17 := by
  intro j hj
  by_cases h : j≤0
  · obtain ⟨u,_,_⟩ := shared p
    obtain ⟨v,_,_⟩ := shared q
    rw [restore3,if_neg (by omega),toggle,assign,if_neg (by omega),
      show j=0-↑(-j).toNat by omega,u,v]
  by_cases i : j=1
  · subst j
    rw [restore3,if_neg (by decide),toggle,assign,if_neg (by decide),
      (shared p).2.1,(shared q).2.1]
  by_cases e : j=3
  · subst j
    rw [restore3,if_neg (by decide),toggle,assign,if_pos rfl,(cells q).1,(cells p).1]
    rfl
  rw [restore3,if_pos (by omega),toggle,assign,if_neg e]

theorem restore4_below (p : Ready x processor b) (q : Ready y processor (!b)) :
    below (restore4 (run x 4) (run y 4)) (toggle (run x 4) 1) 13 := by
  intro j hj
  by_cases h : j≤0
  · obtain ⟨_,_,u⟩ := shared p
    obtain ⟨_,_,v⟩ := shared q
    rw [restore4,if_neg (by omega),toggle,assign,if_neg (by omega),
      show j=0-↑(-j).toNat by omega,u,v]
  by_cases e : j=1
  · subst j
    rw [restore4,if_neg (by decide),toggle,assign,if_pos rfl,(cells q).2,(cells p).2]
  rw [restore4,if_pos (by omega),toggle,assign,if_neg e]

def window3 (x y : Row) :=
  if x 1 then assign (run y 240) 3 (run x 240 3)
  else restore3 (run x 240) (run y 240)

def repair (x y : Row) :=
  if run x 272 1 then run (restore4 (run x 241) (run y 241)) 31
  else run (window3 x y) 32

theorem original (x : Row) : repair x x=run x 272 := by
  have r4 : restore4 (run x 241) (run x 241)=run x 241 := by
    funext j;simp [restore4]
  have r3 : restore3 (run x 240) (run x 240)=run x 240 := by
    funext j;simp [restore3]
  rw [repair,window3,r4,r3,unchanged,ite_self,←run_add,←run_add]
  simp

theorem masked (x y : Row) :
    ∃ k : Nat, ∃ z : Row, (k=240 ∨ k=241) ∧ repair x y=run z (272-k) ∧
      (∀ j, z j=run y k j ∨ z j=run x k j) ∧
      (∀ j, z j≠run y k j → 2≤j ∧ j≤17) := by
  rw [repair]
  split
  · refine ⟨241,restore4 (run x 241) (run y 241),Or.inr rfl,rfl,?_,?_⟩
    · intro j;unfold restore4;split <;> simp
    intro j;unfold restore4;split <;> simp_all <;> omega
  refine ⟨240,window3 x y,Or.inl rfl,rfl,?_,?_⟩
  · intro j;unfold window3;split
    · rw [assign];split
      · subst j;simp
      simp
    unfold restore3;split <;> simp
  intro j;unfold window3;split
  · rw [assign];split <;> simp <;> omega
  unfold restore3;split <;> simp_all <;> omega

theorem atLater (h : AtRead x) : AtRead (run x 272) := by
  rw [show 272=237+35 by decide,run_add]
  exact reading (Parity.Choice.finish h)

private theorem hit (p : Pair x y) (e : run x 272 1=true) :
    AtRead (repair x y) ∧ repair x y 1=false := by
  have a := Parity.Choice.finish p.1
  have b := Parity.Choice.finish p.2.1
  rw [p.2.2] at b
  have d := restore4_below a b
  have g := lower a (by rw [←run_add];exact e) d
  rw [←run_add x 237 4,←run_add y 237 4,show 237+4=241 by decide] at g
  rw [repair,if_pos e]
  exact g

private theorem miss (p : Pair x y) (e : run x 272 1=false) :
    AtRead (repair x y) ∧ repair x y 1=true := by
  have a := Parity.Choice.finish p.1
  have b := Parity.Choice.finish p.2.1
  rw [p.2.2] at b
  rw [repair,if_neg (by rw [e];decide),window3]
  cases u : x 1
  · rw [u,Bool.not_false] at a b
    have d := restore3_below a b
    have g := upper a d
    rw [←run_add x 237 3,←run_add y 237 3,show 237+3=240 by decide] at g
    exact g
  rw [u,Bool.not_true,Bool.not_false] at b
  have z := (hot b).2.1
  rw [altered,toggle,←run_add y 237 3,show 237+3=240 by decide,
    (transmitted p.2.1).1,p.2.2,u,Bool.not_true,Bool.not_false,Bool.not_true] at z
  rw [if_pos rfl,(transmitted p.1).1,u,Bool.not_true]
  rw [←run_add] at z
  exact z

theorem preserve (p : Pair x y) : Pair (run x 272) (repair x y) := by
  refine ⟨atLater p.1,?_⟩
  cases e : run x 272 1
  · exact miss p e
  exact hit p e

end Rule30.Quad.Carry
