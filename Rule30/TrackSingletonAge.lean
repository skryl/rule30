import Rule30.TrackSingletonGuard

/-! A low field contains a copy of the front bit and a marker of
the tail position. The high field stores the whole ordinary base-eight
queue. Their sum retains the ordinary FIFO cancellation. -/
namespace Rule30.TrackSingleton
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open TrackBeacon (Word tip)
set_option Elab.async false

def ahead (k : Nat) := match k%8 with
  | 2 => 30
  | 4 => 20
  | 6 => 10
  | _ => 1

def goal (k : Nat) := match k%8 with
  | 2 => 10
  | 4 => 8
  | 6 => 10
  | _ => 0

def scale := 2^96
def place (k : Nat) := 3*ahead k
def rank (k : Nat) := 3*k+place k+1
def unit (k : Nat) := 2^place k
def pointer (k n : Nat) := if n=0 then 0 else 2^(3*(ahead k-goal k)+3*n)%2^(place k+1)

theorem layout (k : Nat) : 3≤place k ∧ place k≤90 ∧ goal k≤ahead k := by
  unfold place ahead goal
  split <;> decide

theorem atEnd (k : Nat) (h : 0<goal k) : pointer k (goal k)=unit k := by
  have e := (layout k).2.2
  rw [pointer,if_neg (by omega),show 3*(ahead k-goal k)+3*goal k=place k by unfold place;omega]
  exact Nat.mod_eq_of_lt (by rw [Nat.pow_succ];have := Nat.two_pow_pos (place k);omega)

theorem beyond {k n : Nat} (h : goal k<n) : pointer k n=0 := by
  have e := (layout k).2.2
  rw [pointer,if_neg (by omega)]
  exact Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 (by unfold place;omega))

def start := 4*scale+1

def test (q : Clock) (k u : Nat) :=
  q.row (2^(3*k)*(start+unit k*u)) (q.tap (rank k))

theorem turns (q : Clock) (k u : Nat) : test q k (u+2)=(!test q k u) := by
  rw [test,test,Nat.mul_add (unit k),←Nat.add_assoc,Nat.mul_add,unit,←Nat.pow_succ,
    ←Nat.pow_add,show 3*k+(place k+1)=rank k by unfold rank;omega]
  exact Bool.eq_not_of_ne (q.front _ _).1

def turn (a b : Bool) := if a then (if b then 0 else 3) else (if b then 1 else 2)
def adjust (q : Clock) (k : Nat) := turn (test q k 0) (test q k 1)

theorem rotations (q : Clock) (k : Nat) :
    adjust q k<4 ∧ test q k (adjust q k)=true ∧
    test q k (adjust q k+1)=true ∧ test q k (adjust q k+2)=false := by
  have a := turns q k 0
  have b := turns q k 1
  have c := turns q k 2
  have d := turns q k 3
  rw [show 0+2=2 by decide] at a
  rw [show 1+2=3 by decide] at b
  rw [show 2+2=4 by decide] at c
  rw [show 3+2=5 by decide] at d
  unfold adjust
  cases x : test q k 0 <;> cases y : test q k 1 <;>
    simp only [turn,Bool.false_eq_true,↓reduceIte,Nat.reduceAdd,d,c,b,a,x,y] <;> decide

def low (q : Clock) (k n : Nat) (b : Bool) :=
  start+unit k*(adjust q k+b.toNat)+pointer k n

def age (q : Clock) (k : Nat) (u : Word) :=
  2^(3*k)*(low q k u.length (tip u)+scale*Queue.body u)

theorem limits (q : Clock) (k n : Nat) (b : Bool) :
    4*scale<low q k n b ∧ low q k n b<5*scale := by
  have a : unit k≤2^90 := Nat.pow_le_pow_right (by decide) (layout k).2.1
  have d : pointer k n<2^(place k+1) := by
    unfold pointer
    split
    · exact Nat.two_pow_pos _
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  rw [Nat.pow_succ] at d
  change pointer k n<unit k*2 at d
  have f := (rotations q k).1
  have h : b.toNat≤1 := by cases b <;> decide
  have w := Nat.mul_le_mul_left (unit k) (show adjust q k+b.toNat≤4 by omega)
  unfold low start scale
  omega

theorem odd (q : Clock) (k n : Nat) (b : Bool) : low q k n b%2=1 := by
  have u : 2∣unit k := Nat.dvd_trans (by decide : 2∣2^3) (Nat.pow_dvd_pow 2 (layout k).1)
  have w : 2∣pointer k n := by
    unfold pointer
    split
    · exact Nat.dvd_zero _
    have e : 1≤3*(ahead k-goal k)+3*n := by omega
    have f : 2∣2^(3*(ahead k-goal k)+3*n) :=
      Nat.dvd_trans (by decide : 2∣2^1) (Nat.pow_dvd_pow 2 e)
    have g : 2∣2^(place k+1) := by rw [Nat.pow_succ];exact Nat.dvd_mul_left _ _
    exact (Nat.dvd_mod_iff g).mpr f
  have t := Nat.dvd_mul_right_of_dvd u (adjust q k+b.toNat)
  unfold low start
  omega

end Rule30.TrackSingleton
