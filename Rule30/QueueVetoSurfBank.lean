import Rule30.QueueVetoSurfGrowth
import Rule30.RulerReturn

/-! An upper bank can carry prescribed physical masks at tick one.
The address of each mask is found by finite rank searches. -/
namespace Rule30.QueueVeto.Surf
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

def driver (x : Row) (l d : Int) (e : l≤d)
    (west : Base x l 47) (east : ∀i>d,x i=false) : Clock where
  x := x
  d := d
  P := 1
  E := 0
  H := by
    intro i h
    change (x (i+1-1) ^^ (x (i+1) || x (i+1+1)))=x i
    rw [Int.add_sub_cancel,east (i+1) (by omega),east (i+1+1) (by omega)]
    simp
  B j := (d-inspect l (2^j)).toNat
  L j := by
    have g := interior l (2^j)
    rw [Nat.one_mul,show d-↑(d-inspect l (2^j)).toNat=inspect l (2^j) by omega]
    exact west.changed _

structure Bank where
  raw : Row
  size : Nat
  left : Base raw (-88-143*size) 47
  top : ∀j≥(33:Int),raw j=Swell.row false false j

namespace Bank

def start : Bank where
  raw := Swell.row false false
  size := 0
  left := Swell.western _ _
  top := fun _ _ => rfl

variable (u : Bank)

theorem blank (i : Int) (e : i>39) : u.raw i=false :=
  (u.top _ (by omega)).trans (Swell.blank _ _ _ (by omega))

def clock := driver u.raw (-88-143*u.size) 39 (by omega) u.left u.blank
def rank (k : Nat) := u.clock.tap k

theorem edge (k : Nat) : Rightmost (Ruler.frame u.raw (2^k)) u.raw (u.rank k) := by
  have h := u.clock.change k
  rw [Clock.row,show u.clock.P=1 from rfl,Nat.one_mul] at h
  exact h

theorem third : u.rank 3=33 := by
  have h := (Swell.driver false false).change 3
  rw [Clock.row,show (Swell.driver false false).P=1 from rfl,Nat.one_mul] at h
  change Rightmost (Ruler.frame (Swell.row false false) (2^3))
    (Swell.row false false) (Swell.rank false false 3) at h
  rw [show Swell.rank false false 3=33 from Swell.taps false false 3] at h
  exact (u.edge _).unique (Ruler.Logic.replicates h (fun j g => u.top j (by omega)))

theorem gate : Ruler.frame u.raw 1 (u.rank 3)=false := by
  rw [u.third,Ruler.same u.top 1 _ (by omega)]
  decide +kernel

theorem decrease (k : Nat) : u.rank (k+1)<u.rank k := u.clock.decrease k

theorem earlier {j k : Nat} (h : j≤k) : u.rank k≤u.rank j := by
  induction h with
  | refl => omega
  | step _ ih => exact Int.le_trans (Int.le_of_lt (u.decrease _)) ih

theorem free (k : Nat) : u.rank (6+k)<33 := by
  have h := u.earlier (j:=4) (k:=6+k) (by omega)
  have t := u.decrease 3
  rw [u.third] at t
  exact Int.lt_of_le_of_lt h t

end Bank

end Rule30.QueueVeto.Surf
