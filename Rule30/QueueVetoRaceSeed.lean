import Rule30.QueueVetoRaceEdit

/-! Pack the complete half-line needed by the detector up to a chosen
finite length. All cells still have the literal formula in RaceCode. -/
namespace Rule30.QueueVeto.Race
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Fast (Top)
open HiddenTile.Ivy.Fifo (Word line)
open Penta
open Penta.Needle (Counts Loaded Stamp View Key)
open Watched.Control.Motion.Vault (Ray.walk)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

namespace Packed

def period : Nat := 0x6216b7969083e8c4e8ef7c8f07373290f2f9
def seed (a b : Bool) : Nat → Nat
  | 0 => literal a b
  | n+1 => Plan.Packed.join 1 143 period (seed a b n)

variable (a b i j : Bool)

theorem packed (n : Nat) : Top (row a b) (14-143*↑n) (seed a b n) := by
  induction n with
  | zero => exact patch a b
  | succ n ih =>
    intro k
    rw [seed]
    by_cases h : k<143
    · have f := Plan.Packed.join_left (L:=1) (x:=period) (y:=seed a b n) (j:=0)
        (by decide) h
      simp only [Plan.Packed.bit,Nat.one_mul,Nat.add_zero] at f
      rw [f,base _ _ _ (by omega)]
      have g := (by decide +kernel : ∀r : Fin 143,
        period.testBit r.val=bit (2+↑r.val)) ⟨k,h⟩
      rw [g]
      exact same (by dsimp;omega)
    have f := Plan.Packed.join_right (L:=1) (x:=period) (y:=seed a b n) (j:=0)
      (Nat.le_of_not_gt h)
    simp only [Plan.Packed.bit,Nat.one_mul,Nat.add_zero] at f
    rw [f,←ih]
    congr 1
    omega

theorem atTime (t : Nat) :
    Top (movie a b i j t) (↑t-↑(844:Nat)) (lane 844 (seed a b 6) (pulses a i j) t) :=
  tracked (packed a b 6) _ _

def stage (a b i j : Bool) (t : Nat) :=
  lane 844 (seed a b 6) (pulses a i j) t >>> 876

theorem exposed (t : Nat) : Top (movie a b i j t) (32+↑t) (stage a b i j t) := by
  have h := (atTime a b i j t).higher 876
  rwa [show (t:Int)-↑(844:Nat)+↑(876:Nat)=32+↑t by omega] at h

theorem firstReturn : ∀a b i j,stage a b i j 16=data a b := by decide +kernel
theorem secondReturn : ∀a b i j,stage a b i j (due (a ^^ i))=data (a ^^ i) b := by decide +kernel

end Packed

variable (a b i j : Bool)

theorem firstRead : movie a b i j 16 51=a := by
  have h := Packed.exposed a b i j 16 3
  rw [Packed.firstReturn] at h
  exact h.trans (by cases a <;> cases b <;> decide)

theorem secondRead :
    movie a b i j (due (a ^^ i)) (34+↑(due (a ^^ i)))=b := by
  have h := Packed.exposed a b i j (due (a ^^ i)) 2
  rw [Packed.secondReturn,
    show 32+↑(due (a ^^ i))+↑(2:Nat)=(34:Int)+↑(due (a ^^ i)) by omega] at h
  exact h.trans (by cases (a ^^ i) <;> cases b <;> decide)

end Rule30.QueueVeto.Race
