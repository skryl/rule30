import Rule30.CompassBellApertureSevenSoundSlotGap

/-! All missing runs of the given size share a single multiplier.
The negative tap is also proved to have no nonempty Queue parse.
The phase and multiplier do not depend on any literal data bit. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Transfer
open SparseTag
open Rotor.Front.Pair.Compass.Queue.Flare
open ForwardLoom.Lens (factor)

def site (n : Nat) := 3*index n+1

theorem bound (n p : Nat) (l : p≤n+1) : power n p+6≤3*index n := by
  have h := long n
  unfold power
  omega

theorem rankDiv (n : Nat) : 2^(3*index n)∣rank n := Rotor.Front.Pair.Compass.Queue.aligned _ _

theorem bad (n p : Nat) (l : p≤n+1) :
    Strike.Bad (power n p) (rank n+gap n p) := by
  have z : 2^(power n p+6)∣rank n :=
    Nat.dvd_trans (Nat.pow_dvd_pow 2 (bound n p l)) (rankDiv n)
  refine ⟨63,.inr rfl,?_⟩
  rw [←Nat.mod_add_mod,Nat.mod_eq_zero_of_dvd z,Nat.zero_add,gap,Nat.pow_add,
    Nat.mul_mod_mul_left,show 2^6=64 from rfl,residue]

def bank (n : Nat) : Bank where
  ref := Later.ref
  j := site n
  pivot := rank n
  last := n+1
  gap := gap n
  bit := power n
  odd := fun _ => odd n
  fixed := by
    obtain ⟨r,e⟩ := rankDiv n
    refine ⟨4*r,?_⟩
    rw [e,site,Nat.pow_succ,Nat.pow_succ,←Nat.mul_assoc 16,Nat.mul_comm 16,
      Nat.mul_assoc _ 2 2,Nat.mul_assoc,Nat.mul_assoc]
    congr 1;omega
  small := by intro p l;have := bound n p l;unfold site;omega
  rise := by intro i k l;unfold power;omega
  scale := by intro _ _;rfl
  uneven := by intro _ _;have := residue n;omega

def dial (n : Nat) := (bank n).dial (fun _ => false)
def gain (n : Nat) := Bank.gain (dial n)
def scale (n : Nat) := 13*(Later.ref.P*factor (dial n))
def period (n : Nat) := Later.ref.P*gain n

def basis (n : Nat) : Shell.Choice where
  ref := Focus.age Later.ref (bank n).phase
  k := site n
  order := Focus.orderOf (Rotor.Front.Pair.Compass.Queue.Fast.raw Extended.prog)
  power := Focus.power (Rotor.Front.Pair.Compass.Queue.Fast.raw Extended.prog)

theorem calibration (n p : Nat) (l : p≤n+1) :
    let c := (basis n).ref
    c.row (gain n*rank n) (c.tap (site n))=true ∧
      c.row (gain n*(rank n+gap n p)) (c.tap (site n))=false := by
  have z := (bank n).realize (fun _ => false) p l
  dsimp only at z
  rw [Bank.tap,Bank.row,Bank.row] at z
  exact z

theorem pace (n : Nat) : period n=533*scale n := by
  rw [period,scale,gain,Bank.gain,Frame.factorEq,Nat.mul_left_comm Later.ref.P 6929]
  omega

theorem positive (n : Nat) : 0<period n := by
  rw [pace,scale]
  exact Nat.mul_pos (by decide) (Nat.mul_pos (by decide)
    (Nat.mul_pos Later.ref.positive (by unfold factor;omega)))

end Rule30.Watched.Control.Seven.Edge.Sound.Transfer
