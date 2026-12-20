import Rule30.BobbinLogicReturnSubstExact
import Rule30.BobbinLogicReturnSubstRibbon

/-! Complete criterion for reversing the Ribbon substitution commands
on unrestricted binary words. The decoder may vary its exit cursor
arbitrarily with the data. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Subst.Ribbon
open Calls.Tail.Mirror.Carry.Ribbon.Scale
open Calls.Tail.Mirror.Carry.Ribbon
open HiddenTile.Ivy.Fifo (Word)
open Action (below)
set_option Elab.async false

theorem compose (ops : List Op) (w : Word) :
    Scale.run ops w=replace (code ops false) (code ops true) w := by
  induction w with
  | nil =>
    induction ops with
    | nil => rfl
    | cons o os ih => exact ih
  | cons i w ih =>
    rw [show i::w=[i] ++ w from rfl,joined,replace.append,replace.one,ih]
    cases i <;> rfl

theorem impossible (ops : List Op) (h : ∃o,o ∈ ops ∧ o≠.swap) (s a b : Tape)
    (z : a ++ b≠b ++ a) :
    ¬ ∀w,below (expand a b (Scale.run ops w)) s=expand a b w := by
  intro e
  exact Subst.irreversible (s:=s) (separate ops) (grows ops h) z
    (fun w => by rw [←compose];exact e w)

theorem cancel (ops : List Op) (h : ∀o,o ∈ ops → o=.swap) (w : Word) :
    Scale.run ops.reverse (Scale.run ops w)=w := by
  have seq (xs ys : List Op) (w : Word) :
      Scale.run (xs ++ ys) w=Scale.run ys (Scale.run xs w) := by
    induction xs generalizing w with
    | nil => rfl
    | cons i xs ih => exact ih _
  induction ops generalizing w with
  | nil => rfl
  | cons i os ih =>
    have e := h i (List.mem_cons_self ..)
    subst i
    rw [List.reverse_cons,seq]
    change Scale.run [.swap] (Scale.run os.reverse (Scale.run os (w.flatMap (subst .swap))))=w
    rw [ih
      (fun i g => h i (List.mem_cons_of_mem _ g))]
    change (w.flatMap (subst .swap)).flatMap (subst .swap)=w
    induction w with
    | nil => rfl
    | cons i w k =>
      change (!(!i))::(w.flatMap (subst .swap)).flatMap (subst .swap)=i::w
      rw [k,Bool.not_not]

/-- The alphabet consists of the literal residues 0 and 2. -/
theorem exactly (ops : List Op) :
    (∃s,∀w,below (Calls.Tail.Mirror.Carry.Ribbon.tape (Scale.run ops w)) s=
      Calls.Tail.Mirror.Carry.Ribbon.tape w) ↔ ∀o,o ∈ ops → o=.swap := by
  constructor
  · rintro ⟨s,h⟩ o a
    apply Classical.byContradiction
    intro ne
    apply impossible ops ⟨o,a,ne⟩ s [0] [2] (by decide)
    intro w
    rw [literal,literal]
    exact h w
  intro e
  refine ⟨ops.reverse.flatMap Scale.clock,?_⟩
  intro w
  have r := (perform ops.reverse (Scale.run ops w)).2
  rwa [cancel ops e w] at r

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Subst.Ribbon
