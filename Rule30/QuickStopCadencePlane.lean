import Rule30.QuickStopCadenceInputsCausal

/-! A single support for four independently loaded bits. Each input line has stride eight. No support bit depends on any input. -/
namespace Rule30.Quick.Stop.Free.Port.Cadence.Plane

open Triplet (Word Cfg before ended)

def support := 0x19c3380c4a5a8e
def bits (a b c d : Bool) :=
  support ^^^ (if a then 2^80 else 0) ^^^ (if b then 2^23 else 0) ^^^
    (if c then 2^88 else 0) ^^^ (if d then 2^31 else 0)
def board (a b c d : Bool) := seedRow (bits a b c d)

/-- A four-column reader. Site 31 enables the even data line. -/
def head (y : Row) := if y 3 then y 30 else y 31 && y 84
def extra (y : Row) := !(run y (if y 3 then 1 else 2) 30)
def read : Nat → Row → Word
  | 0,y => if empty y then [] else codeword (y 3) (extra y)
  | n+1,y => if empty y then [] else
    let w := read n (next y)
    head y :: if append y then w.dropLast.dropLast else w

def tape (y : Row) := read 6 y
def contact (a b c d : Bool) (j : Nat) := run (board a b c d) (atTime j)

theorem layout (a b c d : Bool) (i : Int) :
    board a b c d i=(if i=81 then a else if i=24 then b else
      if i=89 then c else if i=32 then d else seedRow support i) := by
  by_cases l : i≤0
  · obtain ⟨j,rfl⟩ : ∃j : Nat,i= -↑j := ⟨(-i).toNat,by omega⟩
    rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),
      board,seedRow,seedRow,Decade.west,Decade.west]
  obtain ⟨j,rfl⟩ : ∃j : Nat,i=1+↑j := ⟨(i-1).toNat,by omega⟩
  rw [board,seedRow,seedRow,Decade.east,Decade.east]
  by_cases hi : j<89
  · have m : ∀ a b c d : Bool,∀ j : Fin 89,
        (bits a b c d).testBit j.val=(if 1+(j.val:Int)=81 then a else
        if 1+(j.val:Int)=24 then b else if 1+(j.val:Int)=89 then c else
        if 1+(j.val:Int)=32 then d else support.testBit j.val) := by decide +kernel
    exact m a b c d ⟨j,hi⟩
  have bound : bits a b c d<2^89 := by cases a <;> cases b <;> cases c <;> cases d <;> decide
  have h := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_gt hi)
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le bound h),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : support<2^89) h)]

/-- The ordinary Cadence certificate checks the enable values in place of
    the discarded data. The two active writes remain the same. -/
def controls (b d : Bool) : Word := [true,b,true,d]

private def index (a b c d : Bool) : Fin 28 :=
  if b then (if d then 8 else if a && !c then 23 else 7) else 17

theorem load (a b c d : Bool) : Rel 6 (start (controls b d)) (board a b c d) := by
  apply sound (i:=index a b c d)
  cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel

end Rule30.Quick.Stop.Free.Port.Cadence.Plane
