import Rule30.QuickStopCadenceDuet

/-! Only sites 48 and 45 vary with input. The entire moving reader starts at site 44 and never needs positions outside five fixed offsets. -/
namespace Rule30.Quick.Stop.Free.Port.Cadence.Duet

open Rotor.Front.Pair.Compass.Queue.Fast (Top)
open Watched.Control.Motion.Vault.Ray (walk)

def support := 0xf0c16a5a8e
def label (a b : Bool) := 41+16*a.toNat+2*b.toNat
def bits (a b : Bool) := support ||| (label a b <<< 43)
def board (a b : Bool) := seedRow (bits a b)
def first (a b : Bool) : Node := if a then if b then 9 else 5 else if b then 3 else 0

theorem upper (a b : Bool) : Top (board a b) 44 (label a b) := by
  intro i
  rw [show (44:Int)+↑i=1+↑(43+i:Nat) by omega,board,seedRow,Decade.east,bits,
    Nat.testBit_or,Nat.testBit_shiftLeft,decide_eq_true (by omega),Bool.true_and,
    Nat.add_sub_cancel_left,Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : support<2^43)
      (Nat.pow_le_pow_right (by decide) (by omega))),Bool.false_or]

theorem init (a b : Bool) : Primed (board a b) := by
  apply Port.init
  cases a <;> cases b <;> decide

theorem literal (a b : Bool) (i : Int) :
    board a b i=(if i=48 then a else if i=45 then b else board false false i) := by
  by_cases l : i≤0
  · obtain ⟨j,rfl⟩ : ∃j : Nat,i= -↑j := ⟨(-i).toNat,by omega⟩
    rw [if_neg (by omega),if_neg (by omega),board,board,seedRow,seedRow,Decade.west,Decade.west]
  obtain ⟨j,rfl⟩ : ∃j : Nat,i=1+↑j := ⟨(i-1).toNat,by omega⟩
  rw [board,board,seedRow,seedRow,Decade.east,Decade.east]
  by_cases hi : j<64
  · have m : ∀ a b : Bool,∀ j : Fin 64,
        (bits a b).testBit j.val=(if 1+(j.val:Int)=48 then a else
        if 1+(j.val:Int)=45 then b else (bits false false).testBit j.val) := by decide +kernel
    exact m a b ⟨j,hi⟩
  have bound : bits a b<2^64 := by cases a <;> cases b <;> decide
  have h := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_gt hi)
  rw [if_neg (by omega),if_neg (by omega),Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le bound h),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : bits false false<2^64) h)]

theorem loaded (a b : Bool) : Rel (board a b) 44 (start a b) := by
  refine ⟨first a b,?_,?_⟩
  · have g : tag (first a b)=label a b := by cases a <;> cases b <;> decide
    rw [g];exact upper a b
  apply eq_cfg
  cases a <;> cases b <;> decide +kernel

end Rule30.Quick.Stop.Free.Port.Cadence.Duet
