import Rule30.BobbinLogicReturnTransferRun

/-! Reinstall the computed unary value as the next accumulator. An
arbitrary finite sequence of independently supplied countdown values
can now be added in one run. Each timer is supplied once. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Transfer
open Action (rep)
open Drift (Sends)
open Duet (Reach)
open HiddenTile.Ivy.Fifo (line)
open Reel (ticks)
set_option Elab.async false

def returnPath : Tape := [3,4,4,4,4,4,4,4,4,4,4,3,3,2,4]

theorem restore (k : Nat) :
    Sends returnPath (Scale.unary k) returnPath (ticks 1 k) := by
  apply Scale.copies
  apply Reel.sound
  decide +kernel

def endKey (s : State) := Exact.key 4 ⟨4,4::store s⟩

def feed (s : State) (y : Nat) :=
  Drift.command 4 (Scale.route .push) (Drift.command 4 returnPath (endKey s++timer y))

theorem refresh (s : State) (x y : Nat) :
    Reach (Scale.start (feed s y) x) (load s x y) := by
  have h : turns (Scale.start (feed s y) x) (Scale.route .push).length=
      Scale.start (Drift.command 4 returnPath (endKey s++timer y)) (5*x) :=
    by
      have h := Drift.compute .push x (Drift.command 4 returnPath (endKey s++timer y))
      rw [show Scale.denom .push=1 by rfl,Nat.one_mul] at h
      exact h
  have j := (Drift.written 4 returnPath (endKey s++timer y)).run (restore (5*x)).1
  rw [(restore (5*x)).2] at j
  have k := Duet.partialPass (endKey s) (timer y++ticks 1 (5*x))
  rw [endKey,Exact.unlock] at k
  rw [separate]
  apply (Reach.full h).thenDo
  apply (Reach.full j).thenDo
  simpa only [endKey,List.append_assoc,List.singleton_append] using k

theorem again (s : State) (x y z : Nat) :
    Reach (load (execute (feed s z)) x y) (load s (x+y) z) :=
  ((Reach.full (computed ..)).thenDo (joined _ _)).thenDo (refresh s (x+y) z)

def chain (a : Tape) : List Nat → Tape
  | [] => a
  | y::ys => feed (execute (chain a ys)) y

theorem sequence (a : Tape) (x : Nat) (ys : List Nat) :
    Reach (Scale.start (chain a ys) x) (Scale.start a (x+ys.sum)) := by
  induction ys generalizing x with
  | nil => exact Reach.refl _
  | cons y ys ih =>
    rw [chain,List.sum_cons,←Nat.add_assoc]
    exact (((refresh (execute (chain a ys)) x y).thenDo (Reach.full (computed ..))).thenDo
      (joined _ _)).thenDo (ih _)

theorem successive (a : Tape) (x y : Nat) (ys : List Nat) :
    let w := literal (execute (chain a ys)) x y
    ∃i,Fifo.read w i=Scale.start a (x+y+ys.sum) := by
  obtain ⟨j,_,g⟩ := reached (chain a ys) x y
  obtain ⟨i,_,e⟩ := sequence a (x+y) ys _ j g
  exact ⟨i,e⟩

theorem outcome (a : Tape) (x y : Nat) (ys : List Nat) :
    (∃i,line source (literal (execute (chain a ys)) x y) i=[]) ↔
    drains (Scale.start a (x+y+ys.sum)) := by
  obtain ⟨i,e⟩ := successive a x y ys
  rw [Duet.rest _ i,e]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Transfer
