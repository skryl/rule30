import Rule30.CopperGuardBobbin

/-!
The quiet branch survives forever. The active branch is still
executing actual generated zero pops at the contact. The end
date here is a theorem about the source and is never inspected.
-/
namespace Rule30.Copper.GuardBobbin
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word line tick takeOne)
open ForwardLoom.Bobbin (source X Y Logic.bit)
open ForwardLoom.Bobbin.Fifo
open Queue.Flare.Focus.Path (state live)
open Queue.Binary (age body)

theorem onlyZeros (w : Word) (h : true∉w) : w=zeros w.length := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b
    · rw [List.length_cons,show zeros (w.length+1)=false::zeros w.length
        from List.replicate_succ,←ih (by simpa using h)]
    exact False.elim (h List.mem_cons_self)

theorem noHigh (m : Nat) : true∉zeros m := by simp [zeros]

theorem emptyRecords (a b : Nat) (w : Word) (h : true∉w) :
    records a b w=zeros (span a b w.length) := by
  rw [←extent a b w]
  apply onlyZeros
  simp only [records,List.mem_append,blocks,List.mem_flatMap]
  rintro (⟨u,l,g⟩|g)
  · have : u=false := by
      cases u
      · rfl
      simp [pad,noHigh,h] at l
    subst u;simp [five] at g
  exact noHigh _ g

theorem printZeros (n : Nat) : printed (zeros n)=zeros n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show zeros (n+1)=false::zeros n from List.replicate_succ,
      printed,List.flatMap_cons,←printed,ih]
    rfl

theorem allZeros (a b : Nat) (w : Word) (h : true∉w) :
    line source (input a b w) (K (span a b w.length))=zeros (span a b w.length) := by
  have g := printedAt (records a b w)
  rw [extent,emptyRecords _ _ w h,printZeros] at g
  rw [input,emptyRecords _ _ w h]
  exact g

theorem drops (w : Word) (k m : Nat) (a : line source w k=zeros m) (i : Nat) :
    line source w (k+i)=zeros (m-i) := by
  induction i with
  | zero => exact a
  | succ i ih =>
    rw [Nat.add_succ,tick,ih]
    by_cases h : i<m
    · rw [show m-i=m-(i+1)+1 by omega,
        show zeros (m-(i+1)+1)=false::zeros (m-(i+1)) from List.replicate_succ]
      rfl
    rw [show m-i=0 by omega,show m-(i+1)=0 by omega]
    rfl

def finish (n : Nat) := K n+n

theorem exhausted (a b : Nat) (w : Word) (i : Nat) :
    line source (input a b w) i=[] ↔ true∉w ∧ finish (span a b w.length)≤i := by
  let n := span a b w.length
  have g : 0<n := by unfold n span;omega
  constructor
  · intro h
    have u := (stop a b w).mp ⟨i,h⟩
    refine ⟨u,?_⟩
    by_cases e : K n≤i
    · have v := drops _ _ _ (allZeros a b w u) (i-K n)
      rw [Nat.add_sub_of_le e,h] at v
      have d := congrArg List.length v
      rw [List.length_nil,zeros,List.length_replicate] at d
      unfold finish n at *;omega
    have m := ForwardLoom.Bobbin.blank _ i (K n-i) h
    rw [Nat.add_sub_of_le (by omega)] at m
    have z : zeros n=[] := (allZeros a b w u).symm.trans m
    have := congrArg List.length z
    rw [zeros,List.length_replicate,List.length_nil] at this
    omega
  rintro ⟨u,l⟩
  have e : K n≤i := by unfold finish at l;unfold n;omega
  have v := drops _ _ _ (allZeros a b w u) (i-K n)
  rw [Nat.add_sub_of_le e,show span a b w.length-(i-K n)=0 by unfold finish at l;unfold n;omega] at v
  exact v

theorem active (a b : Nat) (w : Word) (k : Nat) :
    live source (input a b w) k ↔ true∈w ∨ k≤finish (span a b w.length) := by
  constructor
  · intro e
    by_cases h : true∈w
    · exact Or.inl h
    exact Or.inr (Nat.le_of_not_gt fun g => e _ g ((exhausted _ _ _ _).mpr ⟨h,Nat.le_refl _⟩))
  intro h i l z
  obtain ⟨x,y⟩ := (exhausted a b w i).mp z
  exact h.elim x (by omega)

end Rule30.Copper.GuardBobbin
