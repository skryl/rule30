import Rule30.PentaTwistSource

/-! Digit five is present at the stated command, at phase one. Every
candidate replacement has exactly the same surrounding tape. -/
namespace Rule30.Penta.Slant.Twist
open HiddenTile.Ivy.Fifo (Word config cursor)
open Rotor.Front.Pair.Compass.Triad (iterateAdd)
set_option Elab.async false

def head (d : Bool) (r : Word) : CTS.Config source := ⟨⟨1,by decide⟩,d::r⟩
def tail (x y : Bool) (u v : Word) :=
  ((output x y).drop 6 ++ (words false (lhs u) ++ words true (rhs u v))) ++
    produced (highs 0 ((output x y).take 5))

theorem split (x y d : Bool) (u v : Word) :
    generated x y d u v=(output x y).take 5 ++
      d::((output x y).drop 6 ++ (words false (lhs u) ++ words true (rhs u v))) := by
  simp [generated,nextWord,set]

theorem state {w : Word} {k : Nat} (l : tape w k≠[]) :
    config source w k=⟨cursor source k,tape w k⟩ := by
  have p := HiddenTile.Ivy.Fifo.phase l
  change config source w k=⟨_,(config source w k).tape⟩
  generalize config source w k=c at p ⊢
  cases c with
  | mk s u => dsimp only at p;rw [p]

theorem current (x y d : Bool) (u v : Word) :
    config source (generated x y d u v) 5=head d (tail x y u v) := by
  have h := block (generated x y d u v) 0 _ _ (split x y d u v)
  have g : ((output x y).take 5).length=5 := by cases x <;> cases y <;> rfl
  rw [Nat.zero_add,g,List.cons_append] at h
  rw [state (by rw [h];simp),h]
  rfl

theorem reset (x y : Bool) (u v : Word) :
    let w := program x y u v
    config source w w.length=CTS.initial source (generated x y (x ^^ y) u v) := by
  let w := program x y u v
  have h : tape w w.length=generated x y (x ^^ y) u v := complete x y _ _
  have p : cursor source w.length=⟨0,by decide⟩ := by
    apply Fin.ext
    change w.length%2=0
    unfold w program;rw [size];omega
  change config source w w.length=_
  rw [state (by rw [h,split];simp),h,p]
  rfl

theorem actual (x y : Bool) (u v : Word) :
    let w := program x y u v
    config source w (w.length+5)=head (x ^^ y) (tail x y u v) := by
  dsimp only
  have m := reset x y u v
  dsimp only [config] at m
  rw [config,iterateAdd,m]
  exact current _ _ _ _ _

theorem reduction {w : Word} {k : Nat} {d : Bool} {r : Word}
    (h : config source w k=head d r) :
    drains w ↔ Halts CTS.next CTS.halted (head d r) := by
  rw [←h]
  constructor
  · rintro ⟨i,p⟩
    have hi : k≤i := by
      have t : tape w k≠[] := by
        change (config source w k).tape≠[]
        rw [h,head];simp
      exact Nat.le_of_not_lt fun l => Veil.earlier_live _ _ _ t _ l p
    refine ⟨i-k,?_⟩
    rw [config,←iterateAdd,Nat.add_sub_of_le hi]
    exact p
  rintro ⟨i,p⟩
  refine ⟨k+i,?_⟩
  rw [iterateAdd];exact p

theorem outputTest (x y d : Bool) (u v : Word) :
    Halts CTS.next CTS.halted (head d (tail x y u v)) ↔
      d=true ∧ u.count true<v.count true :=
  (reduction (current x y d u v)).symm.trans (test x y d u v)

theorem correct (x y : Bool) (u v : Word) :
    drains (program x y u v) ↔ (x ^^ y)=true ∧ u.count true<v.count true :=
  (reduction (actual x y u v)).trans (outputTest x y (x ^^ y) u v)

end Rule30.Penta.Slant.Twist
