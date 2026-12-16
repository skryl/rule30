import Rule30.TrackQuorumHeader
import Rule30.Packet

/-! Bit-parallel Rule 30 on the finite reference. One mask records
all spatial words, a second mask all temporal words. The checker
uses the full growing support, with no periodic wraparound. -/
namespace Rule30.TrackQuorum.Scan
open Plan.Packed (ones ones_bit)
open Header (reference value)
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

def act (x : Nat) := (x <<< 2) ^^^ ((x <<< 1) ||| x)
def start := (value <<< 1) ||| 1
def cell (x : Nat) (j : Int) := if 0≤j then x.testBit j.toNat else false
def RowAt (t x : Nat) := ∀j : Int,run reference t j=cell x (j+t)

theorem origin : RowAt 0 start := by
  intro i
  rw [run,reference,cell,Int.natCast_zero,Int.add_zero]
  by_cases a : i=0
  · subst i;decide
  rw [if_neg a]
  by_cases e : 0<i
  · rw [if_pos e,if_pos (by omega),start,Nat.testBit_or,Nat.testBit_shiftLeft,
      decide_eq_true (by omega),Bool.true_and,show (i-1).toNat=i.toNat-1 by omega]
    have h : (1:Nat).testBit i.toNat=false :=
      Bool.eq_false_iff.mpr (fun w => by have := Nat.testBit_one_eq_true_iff_self_eq_zero.mp w;omega)
    rw [h,Bool.or_false]
  rw [if_neg e,if_neg (by omega)]

theorem update (x : Nat) (j : Int) :
    cell (act x) j=localRule (cell x (j-2)) (cell x (j-1)) (cell x j) := by
  by_cases h : j<0
  · simp [cell,show ¬0≤j by omega,show ¬0≤j-1 by omega,show ¬0≤j-2 by omega,localRule]
  have a : (j-2).toNat=j.toNat-2 := by omega
  have b : (j-1).toNat=j.toNat-1 := by omega
  rw [cell,if_pos (by omega),act,Nat.testBit_xor,Nat.testBit_or,
    Nat.testBit_shiftLeft,Nat.testBit_shiftLeft,localRule]
  simp only [cell,a,b,if_pos (by omega : 0≤j)]
  by_cases y : 2≤j
  · rw [if_pos (by omega),if_pos (by omega),decide_eq_true (by omega),
      decide_eq_true (by omega),Bool.true_and,Bool.true_and]
  have e : j=0 ∨ j=1 := by omega
  rcases e with rfl | rfl <;> rfl

theorem RowAt.next {t x : Nat} (h : RowAt t x) : RowAt (t+1) (act x) := by
  intro i
  rw [run,step,h,h,h,update,show i+↑(t+1:Nat)-2=i-1+↑t by omega,
    show i+↑(t+1:Nat)-1=i+↑t by omega,show i+↑(t+1:Nat)=i+1+↑t by omega]

def code (w t x : Nat) := (x >>> (t+2)) &&& ones w
def push (w t x hist : Nat) := ((hist <<< 1) ||| code 1 t x) &&& ones w

def Spatial (w t z : Nat) := ∀i,i<w → z.testBit i=run reference (t+1) (i+1)
def History (w t z : Nat) := ∀i,i<w → i<t → z.testBit i=run reference (t-i) 1

theorem RowAt.spatial {t x : Nat} (h : RowAt (t+1) x) (w : Nat) :
    Spatial w t (code w t x) := by
  intro i l
  rw [code,Nat.testBit_and,ones_bit,decide_eq_true l,Bool.and_true,Nat.testBit_shiftRight,
    h,cell,if_pos (by omega),show ((i:Int)+1+↑(t+1:Nat)).toNat=t+2+i by omega]

theorem History.next {w t x z : Nat} (h : History w t z) (r : RowAt (t+1) x) :
    History w (t+1) (push w t x z) := by
  intro i a b
  rw [push,Nat.testBit_and,ones_bit,decide_eq_true a,Bool.and_true,
    Nat.testBit_or,Nat.testBit_shiftLeft]
  cases i with
  | zero =>
    rw [decide_eq_false (by decide),Bool.false_and,Bool.false_or]
    exact r.spatial 1 0 (by decide)
  | succ i =>
    rw [decide_eq_true (by omega),Bool.true_and,Nat.succ_sub_one,h _ (by omega) (by omega),
      code,Nat.testBit_and,ones_bit,decide_eq_false (by omega),Bool.and_false,Bool.or_false,
      Nat.succ_sub_succ_eq_sub]

end Rule30.TrackQuorum.Scan
