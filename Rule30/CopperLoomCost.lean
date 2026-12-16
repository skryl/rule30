import Rule30.CopperLoomRail

/-! A bound on actual Bobbin source commands. On equal depths the source has already emptied by the tick of the last moving comparison. -/
namespace Rule30.Copper.Loom
open Rotor.Front.Pair.Compass hiding bit base clock after
open Queue.Flare
open Queue.Flare.Drift.Meet (station)
open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (base trace First double splice slide slideRun slideWord)
open Mill.Socket (bare clock Quiet Hit deadline)
open Packet (Has evolve)
open ForwardLoom.Bobbin.Fifo
open Center.Reverse (word)
set_option Elab.async false

open ForwardLoom.Bobbin (source)
open ForwardLoom.Bobbin.Fifo.Depth (tree pair)
open HiddenTile.Ivy.Fifo (Word)
local notation "steps" => HiddenTile.Ivy.Fifo.line source

theorem childBound (xs : Tape) : (children xs).length≤5*xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [show children (x::xs)=birth x++children xs from rfl,
      List.length_append,List.length_cons]
    have h : (birth x).length≤5 := by decide +revert
    omega

theorem printBound (u : Word) : (printed u).length≤5*u.length := by
  induction u with
  | nil => exact Nat.le_refl _
  | cons b u ih =>
    rw [printed,List.flatMap_cons,←printed,List.length_append,List.length_cons]
    cases b <;> simp [ForwardLoom.Bobbin.X] <;> omega

theorem peelBound (w : Word) (t n : Nat) (h : read w t=pair n n) :
    ∃s,s≤t+(steps w t).length+13*(tree n).length ∧ steps w s=[] := by
  induction n generalizing t with
  | zero =>
    let r := t+(steps w t).length
    have a : read w r=⟨3,[]⟩ := by
      rw [show r=_ from rfl,generation,h,Depth.matched]
    have b : (steps w r).length=8 := by
      rw [show r=_ from rfl,produced,h];rfl
    refine ⟨r+(steps w r).length,?_,?_⟩
    · rw [b,show (tree 0).length=4 from rfl];unfold r;omega
    rw [produced,a];rfl
  | succ n ih =>
    let r := t+(steps w t).length
    have a : read w r=pair n n := by
      unfold r;rw [generation,h,Depth.peel]
    obtain ⟨s,c,d⟩ := ih r a
    have f : (steps w r).length≤10*(tree (n+1)).length := by
      unfold r
      rw [produced,h]
      refine Nat.le_trans (childBound _) ?_
      simp [pair,Depth.digits];omega
    have g := (length n).1
    have z := (length (n+1)).1
    rw [Nat.pow_succ] at z
    exact ⟨s,by unfold r at c f;omega,d⟩

theorem initialRead (u : Word) :
    read (load u) (10*u.length+1)=count 1 u := by
  rw [←time,ForwardLoom.Bobbin.Fifo.exact,transduction]

theorem equalityRead (i : Nat) :
    read (load (joined i i)) (10*(joined i i).length+1)=pair (2*i) (2*i) := by
  rw [initialRead,←transduction,joined,neutral,Depth.bitPrefix,Depth.bitSuffix,
    Depth.tags,←List.append_assoc,←List.flatMap_append,←Depth.tags,←Depth.test,
    Depth.readTags,Depth.digits,List.map_append]
  rfl

theorem emptyBy (i : Nat) : ∃s,s<Drift.Meet.trial (tree (2*i)).length ∧
    steps (load (joined i i)) s=[] := by
  obtain ⟨s,h,g⟩ := peelBound _ _ _ (equalityRead i)
  rw [printedAt] at h
  have b := printBound (joined i i)
  have a : (joined i i).length=12*(tree (2*i)).length+9 := by
    rw [joined,Depth.bitPrefix,Depth.bitSuffix,List.length_append,List.length_append,
      List.length_append,tagLength,show gap.length=5 from rfl,
      show Depth.tail.length=4 from rfl];omega
  have l := List.length_pos_iff.mpr (Depth.large (2*i))
  exact ⟨s,by unfold Drift.Meet.trial;omega,g⟩

end Rule30.Copper.Loom
