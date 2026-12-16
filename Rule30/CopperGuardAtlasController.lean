import Rule30.CopperGuardAtlasClause

/-!
Unroll one physical clause per table row. The installed length is
independent of both the table contents and the actual assignment.
-/
namespace Rule30.Copper.GuardAtlas
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Weave (Machine start input letter cost stream middle slot)
open Track (machine)
open Queue.Flare.Focus.Path (live)
open GuardTrack (table source atCommand size chosen)
set_option maxRecDepth 8192

open GuardDuet (Board)
open Watched.Control.Motion.Duet (Map State second compute)
open Watched.Control.Motion.Duet renaming first → primary

def entries : Nat → List Word
  | 0 => [[]]
  | n+1 => (entries n).map (false::·) ++ (entries n).map (true::·)

theorem count (n : Nat) : (entries n).length=2^n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [entries,List.length_append,List.length_map,List.length_map,ih,Nat.pow_succ];omega

theorem member (x : Word) (n : Nat) : x ∈ entries n ↔ x.length=n := by
  induction n generalizing x with
  | zero => simp [entries]
  | succ n ih =>
    cases x with
    | nil => simp [entries]
    | cons a x => cases a <;> simp [entries,ih]

variable (f : Word → Bool) (x : Word)

def code := (entries x.length).flatMap (clause f x)

theorem bulk (ys : List Word) (h : ∀ y∈ys,y.length=x.length) :
    (ys.flatMap (clause f x)).length=ys.length*(x.length+1) := by
  induction ys with
  | nil => simp
  | cons y ys ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,
      ih (fun v e => h _ (List.mem_cons_of_mem y e)),clause,List.length_append,
      List.length_singleton,length _ _ (h _ List.mem_cons_self).symm,Nat.add_comm]

theorem physicalLength : (code f x).length=2^x.length*(x.length+1) := by
  rw [code,bulk _ _ _ (fun y h => (member y _).mp h),count]

theorem decision (ys : List Word) (b : Bool) :
    compute (ys.flatMap (clause f x)) (if b then 1 else 0)=
      if b=true ∨ x∈ys ∧ f x=true then 1 else 0 := by
  induction ys generalizing b with
  | nil => simp [compute]
  | cons y ys ih =>
    rw [List.flatMap_cons,join,one]
    simp only [List.mem_cons]
    by_cases a : b=true ∨ x=y ∧ f y=true
    · rw [if_pos a,show (1:State)=(if true then 1 else 0) from rfl,ih,if_pos (Or.inl rfl)]
      rcases a with e|⟨rfl,e⟩
      · simp [e]
      simp [e]
    rw [if_neg a,show (0:State)=(if false then 1 else 0) from rfl,ih]
    by_cases q : x=y
    · subst y
      simp at a
      simp [a]
    simp [q] at a ⊢
    simp [a]

theorem correct : primary (compute (code f x) 0)=f x := by
  have h := decision f x (entries x.length) false
  simp only [Bool.false_eq_true,false_or,member,and_iff_right rfl,if_false] at h
  rw [code,h]
  cases f x <;> rfl

end Rule30.Copper.GuardAtlas
