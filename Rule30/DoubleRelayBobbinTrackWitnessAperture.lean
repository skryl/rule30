import Rule30.DoubleRelayBobbinTrackWitnessForce

/-! The stationary observation for each generated command occurs strictly before the moving read of the same actual head. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Witness
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open Queue.Diagonal (Column column)
open Locator (present rank)
open Locator.Probe (field guess due passes)
set_option Elab.async false

open Retry.Sparse (tick)

def apertureAt (p : CTS.Program) (g i : Nat) := tick p g (3*i+1)
def inspectAt (p : CTS.Program) (i t : Nat) := t+(Queue.panel p).P*2^(3*i)

variable {p : CTS.Program} {g i t : Nat} {w : Word}
local notation "X" => Encoding.row (Queue.code p) w
local notation "D" => List.length (Queue.data p)

theorem soon (a : Contact.Open p.size D X i t)
    (v : Retry.tape p w i≠[]) (l : w.length≤i) (h : g≤(Queue.panel p).P) :
    apertureAt p g i<inspectAt p i t := by
  have u := a.full.2.2.2
  have z := (Queue.Diagonal.budget p (3*i+1)).2
  have x := Nat.mul_le_mul_left (Queue.panel p).P (Queue.range 0 w).2
  have b : 2^(Queue.limit 0 w)≤2^(3*i) :=
    Nat.pow_le_pow_right (by decide) (by unfold Queue.limit;omega)
  have m := Nat.mul_le_mul_left (Queue.panel p).P b
  have y : 1≤2^(3*i) := Nat.two_pow_pos _
  have d := Nat.mul_le_mul_left (Queue.panel p).P y
  rw [Nat.mul_one] at d
  rw [Nat.pow_succ,←Nat.mul_assoc (Queue.panel p).P] at z
  have e : 5≤Queue.body (Retry.tape p w i)+1 := by
    cases r : Retry.tape p w i with
    | nil => contradiction
    | cons b u => rw [Queue.body];omega
  have f := Nat.mul_le_mul_left ((Queue.panel p).P*2^(3*i)) e
  unfold Retry.tape at f
  rw [Queue.formula (3*i),←Nat.mul_assoc] at u
  unfold apertureAt tick inspectAt
  omega

theorem reading (a : Contact.Open p.size D X i t) (g : Nat) :
    run (field p g w) (inspectAt p i t)
      (↑(inspectAt p i t)-↑(apertureAt p g i))=false ↔
      (Retry.tape p w i).head?=some true := by
  rw [field,Origin.evolve,Origin.place]
  have e := Retry.Sparse.index_at p g (3*i+1)
  change -(↑(apertureAt p g i):Int)- -↑g=(Queue.panel p).tap (3*i+1) at e
  rw [show (↑(inspectAt p i t):Int)-↑(apertureAt p g i)- -↑g=
    (Queue.panel p).tap (3*i+1)+↑(inspectAt p i t) by omega]
  exact a.raw

end Rule30.DoubleRelay.Bobbin.Track.Witness
