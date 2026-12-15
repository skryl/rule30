import Rule30.ForwardLoomMedianRead

/-! Two candidate epochs on the same moving tap. The selected
polarity at either epoch is independent of the masks. -/
namespace Rule30.ForwardLoom.Median
open Sieve (Bits)
open Rotor.Front.Pair.Compass.Queue (launch formula body aligned)
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Fast renaming raw → header
open Focus.Path (seed state elapsed)

def address (d : Nat) := 3*index d
def rank (d : Nat) (b : Bool) := launch (address d) (payload b)
def age (d : Nat) (u v : Bits) (b : Bool) := rank d b-launch 0 (raw d u v)
def time (d : Nat) (u v : Bits) (b : Bool) := Toll.period*age d u v b
def gap (d : Nat) := 2^(address d+1)*7
def shift (d : Nat) := (seed program).align (address d+1) (rank d true) (gap d) 1 false
def basis (d : Nat) := Focus.age (seed program) (shift d)
def offered (d : Nat) (u v : Bits) := Focus.age (basis d) (launch 0 (raw d u v))

variable {d : Nat} {u v : Bits}

theorem period : (seed program).P=Toll.period := by
  rw [Toll.period,seed,Focus.power,seed,Focus.power]
  decide +kernel

theorem difference (d : Nat) : rank d false=rank d true+gap d := by
  have z : body (payload false)=body (payload true)+2*7 := by decide +kernel
  rw [rank,rank,formula,formula,z,gap,Nat.pow_succ,Nat.mul_assoc _ 2 7,←Nat.mul_add]


theorem limit (d : Nat) : 3*size d<address d := by unfold address index;omega

theorem arrival (h : Fits d u v) (b : Bool) :
    launch 0 (raw d u v)+age d u v b=rank d b := by
  apply Nat.add_sub_of_le
  have g := (Rotor.Front.Pair.Compass.Queue.range 0 (raw d u v)).2
  rw [Rotor.Front.Pair.Compass.Queue.limit,length h,Nat.zero_add] at g
  have e : 2^(address d)≤rank d b :=
    Nat.le_of_dvd (Rotor.Front.Pair.Compass.Queue.range _ _).1 (aligned _ _)
  exact Nat.le_trans g (Nat.le_trans (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt (limit d))) e)

theorem times (h : Fits d u v) :
    time d u v false=time d u v true+Toll.period*gap d := by
  have a := arrival h false
  have e := arrival h true
  rw [difference] at a
  rw [time,time,←Nat.mul_add,show age d u v false=age d u v true+gap d by omega]

theorem separated (h : Fits d u v) : time d u v true<time d u v false := by
  have a : 0<Toll.period*gap d :=
    Nat.mul_pos (period ▸ (seed program).positive) (Nat.mul_pos (Nat.two_pow_pos _) (by decide))
  rw [times h];omega

theorem phase (h : Fits d u v) (b : Bool) :
    let q := offered d u v
    q.row (age d u v b) (q.tap (address d+1))=b := by
  have z := (seed program).pair _ (rank d true) (gap d) 1 7 false (by rw [Nat.mul_one];rfl)
    (by decide)
  dsimp only [offered,basis]
  rw [Focus.aged,Focus.location,Focus.aged,Focus.location,arrival h]
  cases b
  · rw [difference,Nat.add_comm (rank d true),←Nat.add_assoc];exact z.2
  exact z.1

theorem real (h : Fits d u v) :
    state program (raw d u v) (index d)=finish (choice u v) ∧
    elapsed program (raw d u v) (index d)=age d u v (choice u v) := by
  have z : state program (raw d u v) (index d)=finish (choice u v) := (walk h).1
  refine ⟨z,?_⟩
  rw [elapsed,z]
  rfl

theorem active (d : Nat) (u v : Bits) : (offered d u v).Loaded program :=
  Focus.agedLoaded _ _ (Focus.agedLoaded _ _ (Focus.literal program))

theorem speed (d : Nat) (u v : Bits) :
    (offered d u v).P=2^Focus.orderOf (header program) := Focus.power (header program)

end Rule30.ForwardLoom.Median
