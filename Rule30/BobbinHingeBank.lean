import Rule30.BobbinHingeRouteBank

/-! Independent suffix words on the first three histories. They preserve the fourth cursor history, although their descendants can survive on it. -/
namespace Rule30.ForwardLoom.Bobbin.Hinge.Junction
open HiddenTile.Ivy.Fifo (Word line)
open Fifo (Digit Tape State phase scan turns stamp)
open Fifo.Gear (decode)
open Fifo.Gear.Counter (cell)
open Fifo.Action (act below)
open Fifo.Switch (Holds)
set_option Elab.async false
set_option maxRecDepth 12000

def program (s : Lane → Tape) :=
  (s 0).flatMap (packet 0)++(s 1).flatMap (packet 1)++(s 2).flatMap (packet 2)

theorem each (i j : Lane) (v : Tape) :
    Holds (outlet (lane i)) (v.flatMap (packet j)) (if i=j then v else []) := by
  induction v with
  | nil => rw [ite_self];exact ⟨Fifo.Action.none _,(Fifo.Drift.Sends.empty _).2⟩
  | cons r v ih =>
    have h := (sends i j r).append ih
    rw [List.flatMap_cons]
    split <;> rename_i e
    · rw [if_pos e,if_pos e] at h
      exact h
    rw [if_neg e,if_neg e] at h
    exact h

private theorem fixed (i : Lane) (v : Tape) :
    act (v.flatMap (packet i)) (outlet .down)=outlet .down := by
  induction v with
  | nil => exact Fifo.Action.none _
  | cons r v ih => rw [List.flatMap_cons,Fifo.Action.append,fourth,ih]

theorem original (i : Lane) (s : Lane → Tape) :
    Holds (outlet (lane i)) (program s) (s i) := by
  have e := ((each i 0 (s 0)).append (each i 1 (s 1))).append (each i 2 (s 2))
  have v : ∀j : Lane,j=0 ∨ j=1 ∨ j=2 := by decide
  rcases v i with rfl|rfl|rfl <;> simpa only [program,↓reduceIte,
    List.append_nil,List.nil_append,show (0 : Lane)≠1 by decide,show (0 : Lane)≠2 by decide,
    show (1 : Lane)≠2 by decide,show (1 : Lane)≠0 by decide,show (2 : Lane)≠0 by decide,
    show (2 : Lane)≠1 by decide] using e

theorem remaining (s : Lane → Tape) :
    act (program s) (outlet .down)=outlet .down := by
  rw [program,Fifo.Action.append,Fifo.Action.append,fixed,fixed,fixed]


end Rule30.ForwardLoom.Bobbin.Hinge.Junction
