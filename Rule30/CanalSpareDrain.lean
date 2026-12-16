import Rule30.CanalSpareVeto
import Rule30.CopperChimeResult

namespace Rule30.Copper.Spare.DrainWire
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Queue.Dial.Collision (Wire)
open Pulse (Word)
open Queue.Binary (age body)
open Queue.Flare.Focus.Path (live state)
open Queue.Tower.Sentry.Canal
open Repetition
open Ruler (frame)
open GuardFork (Socket)
open Dart (Ray)
set_option maxRecDepth 4096
set_option Elab.async false
open Plan (Target)
variable (p : Target) (w : Word) (j n : Nat)
local notation "q" => Chime.device p w (Chime.command j)
local notation "v" => Chime.input (Chime.source p w)
local notation "s" => link (q) n
local notation "z" => seed (q) (v) n
local notation "tape₀" => Chime.tape (Chime.sender p) (Chime.source p w) (Chime.command j)

/-! Apply the channel to a genuine regenerated Siren flag after
Drain. The socket is still indexed by block j. -/
def decision := !(tape₀).headD true
def row := z
def Heard := Failed (run (row p w j n)) 0

theorem balance : age 0 (v)+(q).elapsed=age (q).command (tape₀) :=
  Chime.balance _ _ _

theorem gate : decision p w j=true ↔ ∃k<j,Drain.Final p w k := by
  rw [decision,Bool.not_eq_true']
  exact (Chime.emphasis (Chime.sender p) (Chime.source p w) j).trans
    ((Chime.localAlarm (Chime.sender p) (Chime.source p w) j).symm.trans
      (Chime.threshold p w j))

theorem wiring :
    (s).Loaded (decision p w j) (z) ∧
    run (z) (s).time ((s).lead 0)=decision p w j ∧
    run (z) (s).time ((s).lead 0+1)=false :=
  ready _ _ n (balance p w j)

theorem exactHit : Heard p w j n ↔ ∃k<j,Drain.Final p w k :=
  ((s).normal _ (wiring p w j n).1).1.trans (gate p w j)

theorem executed (i : Nat) :
    let a := clock (q) (v) n
    let u := Queue.Binary.elapsed (q).prog (v) i
    let y := state (q).prog (v) i
    Queue.Binary.State a y u ∧ Queue.Binary.parse a (q).width (a.row u) i y.tape=true ∧
      ∃ k,0<k ∧ (∀d,Queue.Binary.Move a (Queue.Fast.shape (q).prog) (a.row u) d ↔ d=k) ∧
        u+k=Queue.Binary.elapsed (q).prog (v) (i+1) ∧ Queue.Binary.State a (CTS.next y) (u+k) :=
  advance (q) (v) n i (Chime.productive p w _)

end Rule30.Copper.Spare.DrainWire
