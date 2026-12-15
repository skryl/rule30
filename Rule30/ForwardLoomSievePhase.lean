import Rule30.ForwardLoomSieveSource
import Rule30.ForwardLoomPhaseChoice
import Rule30.CompassQueueFlareFocusSchedule

/-! One phase for the entire length. The time uses the raw launch
with E in the last frame, whether or not that frame contains E.
Every installed E tape has the same complete candidate parse. -/
namespace Rule30.ForwardLoom.Sieve
open Rotor.Front.Pair.Compass.Queue (launch formula aligned)
open Rotor.Front.Pair.Compass.Queue renaming body → digit, append → concatenate
open Rotor.Front.Pair.Compass.Queue.Flare
open Focus.Path (seed state elapsed)
open Token

def address (d : Nat) := 3*index d
def rank (d : Nat) := launch (address d) payload
def age (d : Nat) (u v : Bits) := rank d-launch 0 (raw d u v true)
def time (d : Nat) (u v : Bits) := (seed program).P*age d u v
def level (d : Nat) := 3*(size d-24)+7
def gap (d : Nat) := 2^(level d)*7
def multiplier (d : Nat) := 2^(address d+1-level d)
def shift (d : Nat) := (seed program).align (address d+1)
  (rank d) (gap d) (multiplier d) false
def basis (d : Nat) := Focus.age (seed program) (shift d)
def offered (d : Nat) (u v : Bits) (b : Bool) :=
  Focus.age (basis d) (launch 0 (raw d u v b))

variable {d : Nat} {u v : Bits}

theorem limit (d : Nat) : level d≤address d+1 ∧ 3*size d<address d := by
  unfold level address index;omega

theorem stride (d : Nat) : gap d*multiplier d=2^(address d+1)*7 := by
  rw [gap,multiplier,Nat.mul_right_comm,←Nat.pow_add,Nat.add_sub_of_le (limit d).1]

theorem difference (h : Fits d u v) :
    launch 0 (raw d u v false)=launch 0 (raw d u v true)+gap d := by
  have e := length h true
  rw [raw,List.length_append,mode_size] at e
  have z : digit (token G)=digit (token E)+2^7*7 := by decide +kernel
  rw [formula,formula,Nat.pow_zero,Nat.one_mul,Nat.one_mul,raw,raw,concatenate,concatenate,
    show mode false=G from rfl,show mode true=E from rfl,z,Nat.mul_add,←Nat.mul_assoc,
    ←Nat.pow_add,gap,level,show size d-24=(body d u v).length by omega]
  omega

theorem arrival (h : Fits d u v) : launch 0 (raw d u v true)+age d u v=rank d := by
  apply Nat.add_sub_of_le
  have g := (Rotor.Front.Pair.Compass.Queue.range 0 (raw d u v true)).2
  rw [Rotor.Front.Pair.Compass.Queue.limit,length h true,Nat.zero_add] at g
  have e : 2^(address d)≤rank d :=
    Nat.le_of_dvd (Rotor.Front.Pair.Compass.Queue.range _ _).1 (aligned _ _)
  exact Nat.le_trans g (Nat.le_trans (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt (limit d).2)) e)

theorem phase (h : Fits d u v) (b : Bool) :
    let q := offered d u v b
    q.row (age d u v) (q.tap (address d+1))=b := by
  have z := (seed program).pair _ (rank d) _ _ 7 false (stride d) (by decide)
  dsimp only [offered,basis]
  rw [Focus.aged,Focus.location,Focus.aged,Focus.location]
  cases b
  · rw [difference h,show shift d+(launch 0 (raw d u v true)+gap d+age d u v)=
      shift d+gap d+rank d by have := arrival h;omega]
    exact z.2
  rw [arrival h]
  exact z.1

theorem real (h : Fits d u v) {b : Bool} (e : Accept u v b) :
    state program (raw d u v b) (index d)=finish ∧
    elapsed program (raw d u v b) (index d)=age d u v := by
  have z : state program (raw d u v b) (index d)=finish := (walk h e).1
  refine ⟨z,?_⟩
  rw [elapsed,z,e.1]
  rfl

theorem active (d : Nat) (u v : Bits) (b : Bool) :
    (offered d u v b).Loaded program :=
  Focus.agedLoaded _ _ (Focus.agedLoaded _ _ (Focus.literal program))

theorem speed (d : Nat) (u v : Bits) (b : Bool) :
    (offered d u v b).P=2^Focus.orderOf (Rotor.Front.Pair.Compass.Queue.Fast.raw program) :=
  Focus.power (Rotor.Front.Pair.Compass.Queue.Fast.raw program)

end Rule30.ForwardLoom.Sieve
