import Rule30.WatchHeadCanalDilationSource

/-! The common Bars orbit needs only one extra ordinary forward
shift. Its size is calculated from the prefix and the spare frames.
Neither the grid data nor any source command index occurs in it. -/
namespace Rule30.SparseTag.Square.Dilation
open Rotor.Front.Pair.Compass.Queue (launch formula added)
open Rotor.Front.Pair.Compass.Queue renaming body → digit, append → concatenate
open Pivot (domain)
set_option maxRecDepth 4500

def order (xs : Bits) := 3*(spare xs).length
def factor (xs : Bits) := 2^order xs
def fixed (b : Nat) := Bars.packed (base b)
def lift (n : Nat) (xs : Bits) :=
  factor xs*launch 0 (lead xs)+2^(3*extent n xs.length)*digit (spare xs)
def delta (n : Nat) (xs : Bits) := lift n xs-launch 0 (fixed xs.length)

theorem orderEq (xs : Bits) : order xs=210*lows xs := by rw [order,padding];omega

theorem scale (xs : Bits) :
    factor xs*2^(3*(lead xs).length)=2^(3*(fixed xs.length).length) := by
  rw [factor,order,←Nat.pow_add,fixed,Bars.sizeWord,(baseCount _).1]
  congr 1
  have := span xs;omega

theorem noPad (xs : Bits) (l : spare xs=[]) : lead xs=fixed xs.length := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    cases p
    · cases l
    rw [lead,ih l,fixed,fixed,List.length_cons,base,base,Nat.mul_succ]
    rfl

theorem long (b : Nat) : (fixed b).length=56*(5*b) :=
  (Bars.sizeWord _).trans (congrArg (56*·) (baseCount b).1)

theorem affix (n : Nat) (xs : Bits) :
    launch 0 (fixed xs.length)+delta n xs=lift n xs := by
  apply Nat.add_sub_of_le
  by_cases h : spare xs=[]
  · rw [lift,noPad xs h,factor,order,h,List.length_nil,Nat.mul_zero,Nat.pow_zero,Nat.one_mul]
    exact Nat.le_add_right _ _
  have c := (Rotor.Front.Pair.Compass.Queue.range 0 (fixed xs.length)).2
  rw [Rotor.Front.Pair.Compass.Queue.limit,Nat.zero_add,long] at c
  have l : 0<digit (spare xs) := by
    cases e : spare xs with
    | nil => contradiction
    | cons p w => rw [digit];omega
  have a := Nat.pow_le_pow_right (by decide : 0<2) (show 3*(56*(5*xs.length))≤3*extent n xs.length by
    unfold extent Bars.extent;omega)
  exact Nat.le_trans c (Nat.le_trans a (Nat.le_trans (Nat.le_mul_of_pos_right _ l)
    (Nat.le_add_left _ _)))

theorem balance (n : Nat) (xs w : Bits) (p : domain n w) :
    launch 0 (Bars.input (base xs.length) w)+delta n xs=
      factor xs*launch 0 (raw xs w) := by
  have k := scale xs
  rw [Bars.input,←fixed,added, Rotor.Front.Pair.Compass.Queue.limit,Nat.zero_add,Nat.add_assoc,affix,
    raw,added,Rotor.Front.Pair.Compass.Queue.limit,Nat.zero_add,concatenate,Pivot.fitted n p,
    Nat.mul_add (factor xs),←Nat.mul_assoc,k,Nat.mul_add (2^(3*(fixed xs.length).length)),
    ←Nat.mul_assoc,←Nat.pow_add]
  have a : 3*(fixed xs.length).length+3*size n=3*extent n xs.length := by
    rw [long,extent,Bars.extent];omega
  rw [a,lift,←Nat.add_assoc,Nat.add_right_comm]

theorem address (n : Nat) (xs : Bits) :
    order xs+3*command n xs=3*Bars.indexAt n (base xs.length) := by
  have := levels xs
  rw [command,Bars.indexAt,Bars.indexAt,modeCount,highCount,(baseCount _).1,(baseCount _).2,
    Bars.command,Bars.command,orderEq]
  omega

theorem label (n : Nat) (xs : Bits) :
    factor xs*launch (3*command n xs) (targetAt n xs)=
      Bars.label n (base xs.length).length (Bars.highs (base xs.length)) := by
  rw [formula,factor,←Nat.mul_assoc,←Nat.pow_add,address,Bars.label,formula,
    Bars.indexAt,(baseCount _).1]
  rfl

end Rule30.SparseTag.Square.Dilation
