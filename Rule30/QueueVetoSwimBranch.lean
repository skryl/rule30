import Rule30.QueueVetoSwimResult

/-! Every eleventh raw payload bit reaches phase eight. A changed
bit there switches between no append and appending two highs.
These tests can occur after arbitrarily many earlier commands. -/
namespace Rule30.QueueVeto.Swim
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Fast (Top)
open HiddenTile.Ivy.Fifo (Word line)
open Penta
open Penta.Needle (Counts Loaded Stamp View Key)
open Watched.Control.Motion.Vault (Ray.walk)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
open Swell (answer due)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open Surf
open HiddenTile.Ivy.Fifo (table cursor)

def select (n : Nat) := rawIndex (11*n)
def command (n : Nat) := slot (select n)

variable (a b : Bool) (w : Word) (n : Nat)

theorem stage : command n=8+44*n := by unfold command select slot rawIndex;omega

theorem action (v : Bool) :
    Veil.issue (program a b w) (command n) v=(if v then [true,true] else []) := by
  have g : cursor (program a b w) (command n)=cursor (program a b w) 8 := by
    apply Fin.ext
    change command n%11=8%11
    rw [stage];omega
  rw [Veil.issue,table,g]
  rfl

theorem branch {v : Bool} (h : answer a b=false) (z : w[11*n]?=some v) :
    let k := command n
    let r := select n
    Needle.write (program a b w) (scene a b w) k (stamp a b w k)=
      (if v then [true,true] else []) ∧
    Needle.write (program a b w) (view a b w r) k (record a b w r k)=
      (if v then [] else [true,true]) := by
  have u := (payload a b w _ h z).2.2.2.2
  have q : (tape a b w (command n)).head?=some v := queued a b w (rawSymbol z) h
  constructor
  · rw [writes _ _ _ _ (live a b w h _),q]
    exact action a b w n v
  change Veil.issue (program a b w) (command n) (head a b w (select n) (command n))=_
  rw [show head a b w (select n) (command n)=(!v) from u,action]
  cases v <;> rfl

theorem unbounded (v : Bool) :
    ∃w : Word,w[11*n]?=some v ∧ n<command n ∧
      Needle.write (program false true w) (scene false true w) (command n)
          (stamp false true w (command n)) ≠
        Needle.write (program false true w) (view false true w (select n)) (command n)
          (record false true w (select n) (command n)) := by
  let u := List.replicate (11*n+1) v
  have g : u[11*n]?=some v := by
    rw [List.getElem?_eq_getElem (by simp [u]),List.getElem_replicate]
  refine ⟨u,g,by rw [stage];omega,?_⟩
  obtain ⟨e,d⟩ := branch false true u n (by decide) g
  rw [e,d]
  cases v <;> decide

end Rule30.QueueVeto.Swim
