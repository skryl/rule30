import Rule30.QueueVetoRidgeGrowth
import Rule30.RulerReturn

/-! Arbitrary finite preparations west of the finite decision cones.
The clock addresses can be recovered from the actual, modified row.
The search bound uses the known left edge of the finite patch. -/
namespace Rule30.QueueVeto.Ridge
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Fast (Top)
open HiddenTile.Ivy.Fifo (Word line)
open Penta
open Penta.Needle (Counts Loaded Stamp View Key)
open Watched.Control.Motion.Vault (Ray.walk)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
open Race (answer due)

structure Board (a b : Bool) where
  raw : Row
  width : Nat
  lower : ∀x<14-(width:Int),raw x=bit (x-12)
  upper : ∀x≥(-844:Int),raw x=Race.row a b x

namespace Board

variable {a b : Bool} (u : Board a b)

def start (a b : Bool) : Board a b where
  raw := Race.row a b
  width := 0
  lower := by
    intro x h
    rw [Race.base _ _ _ (by omega)]
    congr 1
    omega
  upper := fun _ _ => rfl

theorem west (t : Nat) (x : Int) (l : x+↑t<14-(u.width:Int)) :
    run u.raw t x=bit (x-12+39*↑t) := by
  induction t generalizing x with
  | zero =>
    rw [run,u.lower x (by omega)]
    congr 1
    omega
  | succ t ih =>
    rw [run,step,ih _ (by omega),ih _ (by omega),ih _ (by omega),
      show x-1-12+39*↑t=x-12+39*↑t-1 by omega,
      show x+1-12+39*↑t=x-12+39*↑t+1 by omega,tick]
    congr 1
    omega

def changed (i j : Nat) := Ruler.frame u.raw (2^i) (38-↑j) ^^ u.raw (38-↑j)
def bound (i : Nat) := 34+286*2^i+286*u.width
def rank (i : Nat) : Int := 38-↑(Odometer.first (u.changed i) (u.bound i))

theorem edge (i : Nat) : Rightmost (Ruler.frame u.raw (2^i)) u.raw (u.rank i) := by
  have z := Odometer.first_spec (u.changed i) (u.bound i)
  constructor
  · intro f
    unfold rank at f
    have h := z.2.2 (by simp [changed,f])
    have pos : 0≤(↑(2^i:Nat):Int) := Int.ofNat_nonneg _
    obtain ⟨d,v⟩ := Race.different i
    have p := z.2.1 (26+286*2^i+286*u.width+d.val) (by rw [h];unfold bound;omega)
    let x : Int := 12-286*↑(2^i:Nat)-286*↑u.width-↑d.val
    have e : Ruler.frame u.raw (2^i) x=u.raw x := by
      rw [changed,show 38-↑(26+286*2^i+286*u.width+d.val:Nat)=x by unfold x;omega] at p
      simpa [Odometer.blank] using p
    rw [Ruler.frame,u.west _ _ (by unfold x;omega),u.lower _ (by unfold x;omega),
      same (j:=40*↑(2^i:Nat)-↑d.val) (by unfold x;omega),
      same (i:=x-12) (j:=-↑d.val) (by unfold x;omega)] at e
    exact v e
  intro j l
  by_cases h : 39≤j
  · have g : Race.rank a b i≤38 := by unfold Race.rank;omega
    rw [Ruler.same u.upper _ j (by omega),u.upper _ (by omega)]
    exact (Race.edge a b i).2 j (by omega)
  have p := z.2.1 (38-j).toNat (by unfold rank at l;omega)
  rw [changed,show 38-((↑(38-j).toNat):Int)=j by omega] at p
  simpa [Odometer.blank] using p

theorem taps (i : Fin 4) : u.rank i.val=32+↑(Race.offset i.val) := by
  rw [←Race.taps a b i]
  exact (u.edge i.val).unique (Ruler.Logic.replicates (Race.edge a b i.val)
    (fun j g => u.upper j (by rw [Race.taps] at g;omega)))

theorem decrease (j : Nat) : u.rank (j+1)<u.rank j := by
  have h := (u.edge (j+1)).1
  rw [Nat.pow_succ,Nat.mul_two,Ruler.add] at h
  have g := Ruler.front (u.edge j) (2^j)
  have b := u.edge j
  rcases Int.lt_trichotomy (u.rank (j+1)) (u.rank j) with v|v|v
  · exact v
  · rw [v] at h
    exact False.elim (h (by rw [Bool.eq_not_of_ne g.1,Bool.eq_not_of_ne b.1,Bool.not_not]))
  exact False.elim (h ((g.2 _ v).trans (b.2 _ v)))

theorem nonincreasing {j k : Nat} (g : j≤k) : u.rank k≤u.rank j := by
  induction k with
  | zero => rw [show j=0 by omega];omega
  | succ k ih =>
    by_cases f : j=k+1
    · rw [f];omega
    exact Int.le_trans (Int.le_of_lt (u.decrease k)) (ih (by omega))

theorem safe {j : Nat} (h : 900≤j) : u.rank j < -844 := by
  have g (k : Nat) : u.rank k+(k:Int)≤38 := by
    induction k with
    | zero => unfold rank;omega
    | succ k ih => have := u.decrease k;omega
  have := g j
  omega

end Board

end Rule30.QueueVeto.Ridge
