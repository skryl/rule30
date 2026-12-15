import Rule30.WatchHeadCanalBarsDates

/-! The extra raw frames scale every defect gap by the same
power of two. Their physical contact column is an ordinary
complementary column with this many low bits omitted. -/
namespace Rule30.SparseTag.Square.Bars
open Rotor.Front.Pair.Compass.Queue (launch formula aligned)
open Rotor.Front.Pair.Compass.Queue renaming body → digit, append → concatenate
open Rotor.Front.Pair.Compass.Queue.Flare
open Focus.Path (seed)
open Cable.Octet (Column)
set_option maxRecDepth 4500

def scale (b : Nat) := 2^(168*b)
def bias (n b h : Nat) := label n b h-scale b*rank n
def power (n b h : Nat) := addressAt n b h+1-168*b
def half (n b h : Nat) := 2^power n b h
def turns (n b h : Nat) := 2^(power n b h-Pivot.bit n)

private theorem grows (a b w : Bits) : digit (a++w)≤digit (a++(b++w)) := by
  rw [concatenate,concatenate,concatenate]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_trans
    (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)) (Nat.le_add_left _ _))) _

variable (n b h : Nat)

theorem after : 168*b+address n≤addressAt n b h := by
  unfold address addressAt command;omega

theorem wider : digit (payload n)≤digit (payloadAt n b) := by
  rw [payloadAt,remnant,stream_append,payload,Ratio.payload]
  exact grows ..

theorem link : bias n b h+scale b*rank n=label n b h := by
  apply Nat.sub_add_cancel
  rw [scale,rank,label,formula,formula,←Nat.mul_assoc,←Nat.pow_add]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<2) (after n b h))
    (Nat.succ_le_succ (wider n b))

theorem scaled : scale b*half n b h=2^(addressAt n b h+1) := by
  have := after n b h
  rw [scale,half,power,←Nat.pow_add,Nat.add_sub_of_le (by omega)]

theorem factorization : turns n b h*Pivot.jump n=half n b h := by
  have a := after n b h
  have e := Pivot.enough n
  rw [turns,Pivot.jump,half,←Nat.pow_add,Nat.sub_add_cancel (by unfold power;omega)]

def column : Column where
  value k := (seed program).row (bias n b h+scale b*k) ((seed program).tap (addressAt n b h+1))
  half := half n b h
  positive := Nat.two_pow_pos _
  opposite j := by
    rw [Nat.mul_add,←Nat.add_assoc,scaled]
    exact Bool.eq_not_of_ne ((seed program).front ..).1

theorem away : scale b*2^(address n)∣bias n b h := by
  have d : scale b*2^(address n)∣label n b h := by
    rw [label,scale,←Nat.pow_add]
    exact Nat.dvd_trans (Nat.pow_dvd_pow 2 (after n b h)) (aligned _ _)
  rw [←link] at d
  exact (Nat.dvd_add_iff_left (Nat.mul_dvd_mul_left _ (aligned _ (payload n)))).mpr d

variable (xs w : Bits)

theorem transfer :
    launch 0 (input xs w)+scale xs.length*launch 0 (intact n)=
      launch 0 (input xs (intact n))+scale xs.length*launch 0 w := by
  rw [input,input,formula,formula,formula,formula,Nat.pow_zero,Nat.one_mul,Nat.one_mul,
      Nat.one_mul,Nat.one_mul,concatenate,concatenate,sizeWord,
      show 3*(56*xs.length)=168*xs.length by omega,←scale,Nat.mul_add,Nat.mul_add]
  omega

theorem map :
    launch 0 (input xs w)+epoch n xs=
      bias n xs.length (highs xs)+scale xs.length*(launch 0 w+age n) := by
  have a := arrival n xs
  have u := link n xs.length (highs xs)
  have r := transfer n xs w
  rw [←Square.arrival,Nat.mul_add] at u
  rw [Nat.mul_add]
  omega

theorem phaseMap (r : Nat) :
    let k := addressAt n xs.length (highs xs)+1
    let q := Focus.age (seed program) (scale xs.length*r)
    q.row (launch 0 (input xs w)+epoch n xs) (q.tap k)=
      (column n xs.length (highs xs)).value (r+(launch 0 w+age n)) := by
  dsimp only
  rw [Focus.aged,Focus.location,map]
  dsimp only [column]
  rw [Nat.mul_add (scale xs.length) r,
      Nat.add_left_comm (bias n xs.length (highs xs))]

end Rule30.SparseTag.Square.Bars
