import Rule30.QueueVetoSurfLoad

/-! The east bank starts at site 440, independent of the two
control bits. Its shift is computed only from the payload. -/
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

def extent (w : Word) := 6+(body w).length
def shift (w : Word) : Int := 440-(install w).rank (extent w)
def shelf (w : Word) : Row := fun x => (install w).raw (x-shift w)
def row (a b : Bool) (w : Word) : Row :=
  fun x => if x<440 then Swell.row a b x else shelf w x

variable (a b : Bool) (w : Word)

theorem west (x : Int) (h : x<440) : row a b w x=Swell.row a b x := if_pos h
theorem east (x : Int) (h : x≥440) : row a b w x=shelf w x := if_neg (by omega)

theorem separated : 407<shift w := by
  have t := (install w).free (body w).length
  unfold shift extent
  omega

theorem base : Base (row a b w) (-88) 47 := by
  intro x h
  rw [west _ _ _ x (by omega),Swell.western _ _ _ h]

theorem blank (x : Int) (h : x>39+shift w) : row a b w x=false := by
  have t := separated w
  rw [east _ _ _ x (by omega)]
  exact (install w).blank _ (by omega)

theorem pins : row a b w 36=a ∧ row a b w 26=b := by
  rw [west _ _ _ 36 (by decide),west _ _ _ 26 (by decide)]
  exact Swell.pins a b

theorem affine (x : Int) : Swell.affine (fun a b => row a b w x) := by
  by_cases h : x<440
  · unfold Swell.affine
    simp only [west _ _ _ x h]
    exact Swell.linear x
  unfold Swell.affine
  simp only [east _ _ _ x (by omega)]

def clock := driver (row a b w) (-88) (39+shift w)
  (by have := separated w;omega) (base a b w) (blank a b w)
def upper (j : Nat) := (clock a b w).tap j

theorem stepAt (t : Nat) (x : Int) :
    run (shelf w) t x=run (install w).raw t (x-shift w) := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    rw [run,run,step,step,ih,ih,ih,show x-1-shift w=x-shift w-1 by omega,
      show x+1-shift w=x-shift w+1 by omega]

theorem shifted (t : Nat) (x : Int) (l : 440≤x) :
    Ruler.frame (row a b w) t x=Ruler.frame (install w).raw t (x-shift w) := by
  rw [Ruler.same (east a b w) _ x l,Ruler.frame,Ruler.frame,stepAt]
  congr 1
  omega

theorem edge (j : Nat) :
    Rightmost (Ruler.frame (row a b w) (2^j)) (row a b w) (upper a b w j) := by
  have h := (clock a b w).change j
  rw [Clock.row,show (clock a b w).P=1 from rfl,Nat.one_mul] at h
  exact h

theorem located {j : Nat} (g : j≤extent w) :
    upper a b w j=(install w).rank j+shift w := by
  have v := (install w).earlier g
  have f : 440≤(install w).rank j+shift w := by unfold shift;omega
  apply (edge a b w j).unique
  constructor
  · rw [shifted _ _ _ _ _ f,east _ _ _ _ f,shelf,Int.add_sub_cancel]
    exact ((install w).edge j).1
  intro x h
  rw [shifted _ _ _ _ _ (by omega),east _ _ _ x (by omega),shelf]
  exact ((install w).edge j).2 _ (by omega)

theorem aligned {j : Nat} (g : j≤extent w) (t : Nat) :
    Ruler.frame (row a b w) t (upper a b w j)=
      Ruler.frame (install w).raw t ((install w).rank j) := by
  have v := (install w).earlier g
  have f : 440≤(install w).rank j+shift w := by unfold shift;omega
  rw [located _ _ _ g,shifted _ _ _ _ _ f,Int.add_sub_cancel]

end Rule30.QueueVeto.Surf
