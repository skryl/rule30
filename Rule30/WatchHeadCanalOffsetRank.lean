import Rule30.WatchHeadCanalOffsetSource

/-! The ordinary launch rank shifts by a sum of independent
powers of two. Every physical shift is a multiple of eleven. -/
namespace Rule30.SparseTag.Square.Offset
open Tide.Duplex.Challenge (batch)
open Pivot (domain missTime tempo K)
open Rotor.Front.Pair.Compass.Queue (launch formula aligned)
open Rotor.Front.Pair.Compass.Queue renaming body → digit, append → concatenate
open Rotor.Front.Pair.Compass.Queue.Flare.Focus.Path (seed)
set_option maxRecDepth 4500

def weight : Bits → Nat
  | [] => 0
  | b::xs => b.toNat+2^42*weight xs

def unpack : Nat → Nat → Bits
  | 0,_ => []
  | k+1,t => decide (t%2=1)::unpack k (t/2^42)

def unitGap := 2^13+2^28
def spacing (n : Nat) := 2^(3*before n)*unitGap
def offset (n : Nat) (xs : Bits) := spacing n*weight xs
def elapsed (n : Nat) (xs : Bits) := (seed program).P*offset n xs
def ageAt (n : Nat) (xs : Bits) := age n-offset n xs
def contact (n : Nat) (xs : Bits) := time n-elapsed n xs
def stamp (n : Nat) (xs : Bits) := missTime n-elapsed n xs
def decode (n t : Nat) :=
  unpack (armSize n) ((missTime n-t)/((seed program).P*spacing n))

theorem readWeight (xs : Bits) : unpack xs.length (weight xs)=xs := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    have a : decide ((b.toNat+2^42*weight xs)%2=1)=b := by
      cases b <;> simp [Bool.toNat] <;> omega
    have e : (b.toNat+2^42*weight xs)/2^42=weight xs := by
      cases b <;> simp [Bool.toNat] <;> omega
    rw [List.length_cons,unpack,weight,a,e,ih]

theorem blockRank (xs : Bits) (v : Bits) :
    digit (blocks xs++v)=digit (batch xs.length++v)+unitGap*weight xs := by
  induction xs with
  | nil => rw [weight,Nat.mul_zero,Nat.add_zero];rfl
  | cons b xs ih =>
    have g : digit (unit b)=digit (frame (some true))+unitGap*b.toNat := by
      cases b <;> decide
    rw [blocks,List.length_cons,show batch (xs.length+1)=frame (some true)++batch xs.length from rfl,
      List.append_assoc,List.append_assoc,concatenate (unit b),concatenate (frame (some true)),
      show (unit b).length=14 from rfl,show (frame (some true)).length=14 from rfl,
      show 3*14=42 from rfl,g,ih,weight,Nat.mul_add,Nat.mul_add,Nat.mul_left_comm unitGap (2^42)]
    omega

variable (n : Nat) (xs w : Bits)

theorem periodic : 11∣elapsed n xs := by
  have a : 11∣unitGap := by decide
  exact Nat.dvd_mul_left_of_dvd
    (Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left_of_dvd a _) _) _

theorem launchAt (a : xs.length=armSize n) (p : domain n w) :
    launch 0 (put n xs w)=launch 0 w+offset n xs := by
  obtain ⟨x,y,l,e,rfl⟩ := structureAt n w p
  have g := blockRank xs y
  rw [a] at g
  rw [split n xs l,formula,formula,Nat.pow_zero,Nat.one_mul,Nat.one_mul,
    concatenate x,concatenate x,l,g,Nat.mul_add,offset,spacing,Nat.mul_assoc]
  omega

variable (a : xs.length=armSize n)
include a

theorem enough : offset n xs<age n := by
  have p : domain n (intact n) := .inl (.inl rfl)
  have u := (Rotor.Front.Pair.Compass.Queue.range 0 (put n xs (intact n))).2
  rw [Rotor.Front.Pair.Compass.Queue.limit,Nat.zero_add,(recover n xs _ a p).1,
    launchAt n xs _ a p] at u
  have t : 2^(3*size n)<2^(address n) := by
    have f := Nat.pow_le_pow_right (by decide : 0<2)
      (show 3*size n+1≤address n by simp only [address,index];omega)
    rw [Nat.pow_succ] at f
    have := Nat.two_pow_pos (3*size n)
    omega
  have v : 2^(address n)≤rank n :=
    Nat.le_of_dvd (Rotor.Front.Pair.Compass.Queue.range _ _).1 (aligned _ _)
  have e := arrival n;omega

theorem prior : elapsed n xs<time n := Nat.mul_lt_mul_of_pos_left (enough n xs a)
  (seed program).positive

theorem rankHeld : offset n xs+ageAt n xs=age n := Nat.add_sub_of_le (Nat.le_of_lt (enough n xs a))

theorem date : elapsed n xs+contact n xs=time n := Nat.add_sub_of_le (Nat.le_of_lt (prior n xs a))

omit a in
theorem strobe : (seed program).P*ageAt n xs=contact n xs := Nat.mul_sub ..

theorem lossDate : elapsed n xs+stamp n xs=missTime n := by
  have g := prior n xs a
  rw [stamp,Nat.add_sub_of_le (by unfold missTime Cable.Oscillator.delay tempo Cable.Duplex.T K;omega)]

theorem readDate : decode n (stamp n xs)=xs := by
  have b := lossDate n xs a
  have e : missTime n-stamp n xs=elapsed n xs := by omega
  have g : 0<(seed program).P*spacing n := Nat.mul_pos (seed program).positive
    (Nat.mul_pos (Nat.two_pow_pos _) (by decide : 0<unitGap))
  rw [decode,e,elapsed,offset,←Nat.mul_assoc,Nat.mul_div_cancel_left _ g,←a,readWeight]

end Rule30.SparseTag.Square.Offset
