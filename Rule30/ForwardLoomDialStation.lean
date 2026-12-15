import Rule30.ForwardLoomDialTrial

/-! A single station for the entire length. The branch input is
just a raw age. All ordinary trajectories, including diagnostic
ones, use the same rate, guard and receiving script. -/
namespace Rule30.SparseTag.Ratio.Dial
open ForwardLoom
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue (launch)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open Balance (Station)
open Escort (Gate)
open Scale (detector)
open Lens (panel dyadic phaseFlag)

variable (n : Nat) (e : Nat)

def gate : Gate where
  work := [some true]
  limit := 0
  ref := panel n
  address := address n
  age := rate n*age n

def station : Station where
  toGate := gate n
  reserve := (gate n).ticks
  fits := Nat.le_refl _

def clock := ForwardLoom.Lens.mount (station n) (dyadic n) (selected n) e
def start := (station n).start (rate n*e)
def edit := (station n).edited (rate n*e)
def code := ForwardLoom.Lens.encode (fun N => station (scale N)) (fun N => selected (scale N))
  (Glass.right program)

theorem encoded (w : Bits) (l : w.length=size n) :
    code.row w=start n (launch 0 w) := by
  rw [code,ForwardLoom.Lens.encoded]
  · rw [l,recovery];rfl
  rw [l,recovery]
  exact ForwardLoom.Lens.origin ..

theorem period : (clock n e).P=2^28*rate n := by
  change (panel n).P*rate n=_
  rw [dyadic]

theorem duration : (station n).ticks=2^28*rate n*age n := by
  change (panel n).P*(rate n*age n)=_
  rw [dyadic,Nat.mul_assoc]

theorem loaded : (clock n e).Loaded program :=
  (ForwardLoom.Lens.header (station n) (dyadic n) (selected n) e _).trans
    (Glass.literal program phaseFlag (index n))

theorem actual :
    (clock n e).x=start n e ∧
    (clock n e).tap (address n+1)+↑(station n).ticks=(station n).point :=
  let a := ForwardLoom.Lens.contact (station n) (dyadic n) (selected n) e
  ⟨a.2.1,a.1⟩

theorem pin : run (start n e) (station n).ticks (station n).point=value n e := by
  rw [start,Station.contact,value,Nat.mul_add]
  rfl

theorem answer : (station n).answer (rate n*e)=value n e := by
  have u : (station n).sample (rate n*e)=value n e := (Station.contact ..).symm.trans (pin n e)
  have s : (station n).sense=true := Lens.sense n
  rw [Gate.answer,s,u];simp

theorem result : detector.eventually (start n e) ↔ value n e=true := by
  rw [start,Station.heard,answer]
  change ForwardLoom.Weave.score [some true] (value n e)≠0 ↔ _
  cases value n e <;> decide

theorem intervention : detector.eventually (edit n e) ↔ value n e=false := by
  rw [edit,Station.reversed,answer]
  change ForwardLoom.Weave.score [some true] (!(value n e))≠0 ↔ _
  cases value n e <;> decide

theorem programmed {i : Nat} (l : i<index n) : Glass.Local phaseFlag (clock n e) i :=
  ForwardLoom.Lens.light (station n) (dyadic n) (selected n) e
    (by change 3*i+4≤3*index n+1;omega) (Lens.all n (by omega))

end Rule30.SparseTag.Ratio.Dial
