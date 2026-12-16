import Rule30.QuickStopCadenceDuplexState

/-! Only sites 58 and 54 vary with input. The entire moving reader starts at site 53 and never needs positions outside five fixed offsets. -/
namespace Rule30.Quick.Stop.Free.Port.Cadence.Duplex

open Rotor.Front.Pair.Compass.Queue.Fast (Top)
open Watched.Control.Motion.Vault.Ray (walk)

def support := 0x214243b7a5a8e
def label (a b : Bool) := 0x505+32*a.toNat+2*b.toNat
def bits (a b : Bool) := support ||| (label a b <<< 52)
def board (a b : Bool) := seedRow (bits a b)
def first (a b : Bool) : Node := if a then if b then 10 else 6 else if b then 3 else 0

theorem upper (a b : Bool) : Top (board a b) 53 (label a b) := by
  intro i
  rw [show (53:Int)+↑i=1+↑(52+i:Nat) by omega,board,seedRow,Decade.east,bits,
    Nat.testBit_or,Nat.testBit_shiftLeft,decide_eq_true (by omega),Bool.true_and,
    Nat.add_sub_cancel_left,Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : support<2^52)
      (Nat.pow_le_pow_right (by decide) (by omega))),Bool.false_or]

theorem init (a b : Bool) : Primed (board a b) := by
  apply Port.init
  cases a <;> cases b <;> decide

theorem literal (a b : Bool) (i : Int) :
    board a b i=(if i=58 then a else if i=54 then b else board false false i) := by
  by_cases l : i≤0
  · obtain ⟨j,rfl⟩ : ∃j : Nat,i= -↑j := ⟨(-i).toNat,by omega⟩
    rw [if_neg (by omega),if_neg (by omega),board,board,seedRow,seedRow,Decade.west,Decade.west]
  obtain ⟨j,rfl⟩ : ∃j : Nat,i=1+↑j := ⟨(i-1).toNat,by omega⟩
  rw [board,board,seedRow,seedRow,Decade.east,Decade.east]
  by_cases hi : j<64
  · have m : ∀ a b : Bool,∀ j : Fin 64,
        (bits a b).testBit j.val=(if 1+(j.val:Int)=58 then a else
        if 1+(j.val:Int)=54 then b else (bits false false).testBit j.val) := by decide +kernel
    exact m a b ⟨j,hi⟩
  have bound : bits a b<2^64 := by cases a <;> cases b <;> decide
  have h := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_gt hi)
  rw [if_neg (by omega),if_neg (by omega),Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le bound h),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : bits false false<2^64) h)]

theorem loaded (a b : Bool) : Rel (board a b) 53 (start a b) := by
  refine ⟨first a b,?_,?_⟩
  · have g : tag (first a b)=label a b := by cases a <;> cases b <;> decide
    rw [g];exact upper a b
  apply eq_cfg
  cases a <;> cases b <;> decide +kernel

def reading (a b : Bool) (t : Nat) := packed (walk (label a b) t)
def schedule (a b : Bool) : Nat → Nat
  | 0 => 0
  | j+1 => let t := schedule a b j
           t+width (reading a b t)

theorem reads (a b : Bool) (t : Nat) : contact (board a b) 53 t=reading a b t :=
  read_top (shifted (upper a b) t)

theorem schedule_eq (a b : Bool) (n : Nat) : date (board a b) 53 n=schedule a b n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [date,schedule,ih,reads]

end Rule30.Quick.Stop.Free.Port.Cadence.Duplex
