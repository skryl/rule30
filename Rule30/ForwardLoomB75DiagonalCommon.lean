import Rule30.ForwardLoomB75DiagonalShared

namespace Rule30.ForwardLoom.B75.Diagonal
open Rule30.TagRelay Rule30.TagRelay.Apex
open Rule30.HiddenTile
open Rule30.HiddenTile.Holly.Home.Sixteen (Nibble Ready span code)
open Rule30.Ruler (frame)
open Rule30.HiddenTile.Fir (view)
open Rule30.Routing.Op (LeftEq)
open Rule30.Packet (Has agree evolve)
open Rule30.Plan.Packed (join)
set_option Elab.async false
set_option maxHeartbeats 2000000

/-! The signal and guard use the same coordinates and literal bits in all
three waiting states. The guard has no reference to a state decoder. -/

open Rule30.TrackChime.Trio (State)
open Rule30.TrackChime.Beat (Kind)
open Beacon.Long (test count)

def Guard (x : Row) := Has x 28 6 36 ∧ Has x 35 13208 496
def startPin (x : Row) (n : Nat) := run x (1048576*n) 34
def present (x : Row) := ∀n,enable x n=true → Guard (run x (1048576*n))

variable {x y : Row} {s : State} {p : Policy} {h : Kind} {d m : Nat}

theorem packedBits (g : Ready x y (encode s)) (a : Guard x) :
    Has x 0 13243 (packed s (x 34)) := by
  have l : Has x 0 28 (code (encode s)) := by
    intro j u
    exact g.word j (Nat.lt_of_lt_of_le u ((by decide +kernel :
      ∀q : State,28≤span (encode q)) s))
  have k : Has x 34 1 (x 34).toNat := by
    intro j u
    rw [show j=0 by omega,Int.natCast_zero,Int.add_zero]
    exact (by decide : ∀b : Bool,b.toNat.testBit 0=b) _
  have suffix : Has x (34+↑(1:Nat)) 13208 496 := a.2
  have rest : Has x (28+↑(6:Nat)) 13209 (join 1 1 (x 34).toNat 496) := k.append suffix
  have top : Has x (0+↑(28:Nat)) 13215 (join 1 6 36 (join 1 1 (x 34).toNat 496)) :=
    a.1.append rest
  exact l.append top

theorem sharedInput (g : Ready x (issue y) (encode s)) (a : Guard x) (l : s≠3) :
    sample x=x 34 := by
  rw [forwards g l,cue,read,atProbe g (packedBits g a)
    ((by decide +kernel : ∀q : State,offset (encode q)≤35) s),sharedEvidence _ _ l]

theorem sharedTurn (g : Ready x (slot p h y) (encode s)) (a : Guard x) (l : s≠3) :
    Ready (run x 1048576) y (encode (p.next h s (x 34))) := by
  have e := step g
  rw [sharedInput g a l] at e
  exact e

theorem transferBit (g : Armed p x d) (a : present x) : agrees x (startPin x) := by
  intro n h
  have r := a n h
  rw [(line g n).2,decide_eq_true_eq] at h
  rw [data,run_add]
  exact sharedInput (loaded g n) r h

theorem sharedAlarm (g : Armed p x d) (a : present x) (dense : Bool) :
    (∃t,test count dense x t) ↔ ∃n,scan p (startPin x) d n=3 :=
  detected g (transferBit g a) _

theorem sharedRepeats (g : Armed p x d) (a : present x) (dense : Bool) :
    (∃j,∀n,j≤n → test count dense x (1048576*n+15679)) ↔
    ∃n,scan p (startPin x) d n=3 :=
  repeats g (transferBit g a) _

end Rule30.ForwardLoom.B75.Diagonal
