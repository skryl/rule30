import Rule30.BobbinLogicTailPrimeEpochSwitchUse
import Rule30.BobbinLogicTailPrimeEpochSwitchAnchor

/-!
The same two-operand computation with a different spatial origin.
Install the reference row at its first aligned sampling date, with
the west edge in a fixed band. A period-20 translation preserves the
east background. The reader of the arithmetic digits is offset with
the installation. The west-facing detector needs no such offset.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
namespace Field.Pair.Prime.Epoch.Half.Memory.Switch.Register.West
open Readout
open Grid.Revisit.Visit.Three
open Grid.Revisit.Visit.Three.SyncWest

set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000

def seed := input false empty
def source := row false seed

theorem fresh : Fresh source := by
  obtain ⟨h,_,_,q⟩ := layout false seed
  refine ⟨h,?_,?_,?_⟩
  · intro z l
    change row false seed z=false
    rw [show z= -↑(37+(-z-37).toNat:Nat) by omega,q]
    let j := (-z-37).toNat
    by_cases e : j=5
    · change seed j=false
      rw [e];rfl
    change seed j=false
    simp [seed,input,empty,show ¬j<6 by unfold j at *;omega]
  · exact q 4
  exact q 3

def date (R : Nat → Nat) (i : Nat) (p : Chain.Signs) (n : Nat) :=
  time (stage (2^i*(Readout.base seed R i p+4*n)+Chain.delay i))

def interval (i : Nat) := 12288*(16*(2^i*4))

theorem positive (i : Nat) : 0<interval i := by
  unfold interval
  have := Nat.two_pow_pos i
  omega

theorem schedule (R : Nat → Nat) (i : Nat) (p : Chain.Signs) (n t : Nat) :
    date R i p (n+t)=date R i p n+interval i*t := by
  unfold date interval time stage
  rw [Nat.mul_add 4,←Nat.add_assoc (Readout.base seed R i p),Nat.mul_add (2^i),
    ←Nat.mul_assoc (2^i) 4 t,Nat.mul_assoc 12288 _ t,Nat.mul_assoc 16 _ t]
  omega

theorem later (R : Nat → Nat) (i : Nat) (p : Chain.Signs) (n q t : Nat) :
    date R i p q=date R i p n+t ↔ ∃k,t=interval i*k ∧ q=n+k := by
  constructor
  · intro e
    have l : n≤q := by
      apply Nat.le_of_not_gt
      intro a
      have c := Nat.mul_lt_mul_of_pos_left a (positive i)
      have u := schedule R i p 0 n
      have v := schedule R i p 0 q
      rw [Nat.zero_add] at u v
      omega
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
    rw [schedule] at e
    exact ⟨k,by omega,rfl⟩
  rintro ⟨k,rfl,rfl⟩
  exact schedule _ _ _ _ _

def patch (R : Nat → Nat) (i : Nat) (p : Chain.Signs) (n : Nat) :=
  SyncWest.anchor source (date R i p n)

theorem exteriors (R : Nat → Nat) (i : Nat) (p : Chain.Signs) (n : Nat) :
    let w := patch R i p n
    (∀z : Int,z< -60 → w z=false) ∧
    (∀z : Int,↑(displacement (date R i p n))<z → w z=wind 11 z) :=
  SyncWest.exterior fresh _ (by unfold date time;omega)

def taps (R : Nat → Nat) (i : Nat) (p : Chain.Signs) (n : Nat) : Split.Signals :=
  fun t j =>
    let tick := interval i*t
    let position : Int := ↑(displacement (date R i p n))+↑tick-↑(37+R (i+(j+2)):Nat)
    Rule30.run (patch R i p n) tick position

theorem sampled (R : Nat → Nat) (i : Nat) (p : Chain.Signs) (n t : Nat) :
    taps R i p n t=physical seed R i p (n+t) := by
  funext j
  let v := date R i p n
  let z : Int := -↑(37+R (i+(j+2)):Nat)
  have e := translated source v (interval i*t) (↑(displacement v)+z)
  rw [show (↑(displacement v):Int)+z-↑(displacement v)=z by omega,show v+interval i*t=date R i p (n+t) from
    (schedule R i p n t).symm,Ruler.frame] at e
  change Rule30.run _ _ (↑(displacement v)+↑(interval i*t)-↑(37+R (i+(j+2)):Nat))=_
  rw [show ↑(displacement v)+↑(interval i*t)-↑(37+R (i+(j+2)):Nat)=
    ↑(displacement v)+z+↑(interval i*t) by unfold z;omega]
  exact e

end Field.Pair.Prime.Epoch.Half.Memory.Switch.Register.West
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
