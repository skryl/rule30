import Rule30.CouplerBeaconSweep
import Rule30.DoubleRelayBobbinTrackTwo

/-! The first raw clearance after the selected command reads
high on a halting sweep. The same site in the moving frame
repeats this signal indefinitely. -/
namespace Rule30.Coupler.Beacon
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Track
set_option maxHeartbeats 390000
set_option maxRecDepth 7000
set_option Elab.async false

variable {α : Type} (a : Alphabet α) (c : Controller α)
open Rotor.Front.Pair.Compass
open Queue.Flare.Focus.Path (state)
open Return (table prog begin atStep out standing)
open Weave (Machine clock)
open Queue (launch panel Panel)
open Queue.Flare.Focus.Path (elapsed reaches)
open Weave.QueueRun (seed)

def tap (P : Word) (j : Nat) := (panel (prog P)).tap (3*j+1)
def stamp (P u : Word) (j n : Nat) :=
  elapsed (prog P) (Weave.input u) j+2^(3*j)+2^(3*j+2)*n
def time (P u : Word) (j n : Nat) :=
  (panel (prog P)).P*stamp P u j n
def port (P : Word) (j t : Nat) := tap P j+↑t
def watch (P u : Word) (j n : Nat) (x : Row) :=
  run x (time P u j n) (port P j (time P u j n))

theorem gain (q : Panel) (j : Nat) (b : Bool) (v : Word) :
    q.stream (launch j (b::v)+2^j) (q.tap (j+1))=(!b) := by
  cases b
  · rw [Queue.pause]
    exact (q.tagged ..).2
  rw [show launch j (true::v)+2^j=launch (j+3) v from Queue.pop ..]
  exact (q.nextRay j v).1

theorem present {P u : Word} {j : Nat} {b : Bool} (f : Fires P u j b) :
    (panel (prog P)).after (seed (machine P) u) (elapsed (prog P) (Weave.input u) j)=
      (panel (prog P)).deck (3*j) (atStep P u j) := by
  have x := (reaches (k:=j) (p:=prog P) (w:=Weave.input u)
      (fun i h => f.1 i (Nat.lt_succ_of_lt h))).2
  change (panel (prog P)).after ((Queue.code (prog P)).row (Weave.input u)) _=_
  rw [Queue.encoded,Queue.install,Panel.deck,Panel.clock,x];rfl

theorem reading {P u : Word} {j : Nat} {b : Bool} (f : Fires P u j b) (n : Nat) :
    watch P u j n (seed (machine P) u)=(!b) := by
  obtain ⟨v,m,_⟩ := f.2.2
  change (panel (prog P)).after (seed (machine P) u) (stamp P u j n) (tap P j)=_
  rw [stamp,Nat.add_assoc,Panel.plus,present f,m,Panel.deck,Panel.clock,←Nat.add_assoc,
    tap,(panel (prog P)).periodic _ _ n _ ((panel (prog P)).decreasing (by omega)),gain]

theorem first {P u : Word} {j : Nat} {b : Bool} (f : Fires P u j b) :
    let q := panel (prog P)
    q.First (q.after (seed (machine P) u) (elapsed (prog P) (Weave.input u) j))
      (q.clear (3*j)) (2^(3*j)) := by
  dsimp only
  rw [present f]
  exact Panel.firstClear _ (Queue.aligned ..)

end Rule30.Coupler.Beacon
