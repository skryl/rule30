import Rule30.QuickStopCadenceResult

/-! All 16 four-bit input words. The two bits capable of
selecting writes occupy independent literal sites. The support
is a function only of the two discarded bits. -/
namespace Rule30.Quick.Stop.Free.Port.Cadence.Independent

open Triplet (Word Cfg before ended)

-- All sites except the two selectors are fixed by a and c.
def support (a c : Bool) : Nat :=
  if a then (if c then 0x66fae3e26a5a8e else 0x19f08100fa5a8e)
  else if c then 0x488318ce0a5a8e else 0xb08a5b6dea5a8e

def pack (a b c d : Bool) :=
  support a c ^^^ (if b then 2^34 else 0) ^^^ (if d then 2^42 else 0)
def board (a b c d : Bool) := seedRow (pack a b c d)

theorem separate (a b c d : Bool) :
    board a true c d=Triplet.flip (board a false c d) 35 ∧
    board a b c true=Triplet.flip (board a b c false) 43 := by
  unfold board
  rw [show (35:Int)=1+↑(34:Nat) by decide,Triplet.one,
    show (43:Int)=1+↑(42:Nat) by decide,Triplet.one]
  cases a <;> cases b <;> cases c <;> cases d <;> exact ⟨rfl,rfl⟩

theorem literal (a b c d : Bool) :
    board a b c d 40=a ∧ board a b c d 35=b ∧
    board a b c d 32=c ∧ board a b c d 43=d := by
  have h := east (pack a b c d) 43
  refine ⟨(h 39 (by decide)).trans ?_,(h 34 (by decide)).trans ?_,
    (h 31 (by decide)).trans ?_,(h 42 (by decide)).trans ?_⟩
  all_goals cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem complement (a b c d : Bool) : board a b c d 28=(!a) := by
  refine (east (pack a b c d) 28 27 (by decide)).trans ?_
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem layout (a b c d : Bool) (i : Int) :
    board a b c d i=(if i=35 then b else if i=43 then d else seedRow (support a c) i) := by
  by_cases e : i=35
  · rw [if_pos e,e,(literal a b c d).2.1]
  rw [if_neg e]
  by_cases f : i=43
  · rw [if_pos f,f,(literal a b c d).2.2.2]
  rw [if_neg f]
  have h : board a false c false=seedRow (support a c) := by
    simp [board,pack]
  rw [←h]
  cases b <;> cases d
  · rfl
  · rw [(separate a false c false).2,Triplet.flip,if_neg (Ne.symm f)]
  · rw [(separate a false c false).1,Triplet.flip,if_neg (Ne.symm e)]
  rw [(separate a false c true).1,Triplet.flip,if_neg (Ne.symm e),
    (separate a false c false).2,Triplet.flip,if_neg (Ne.symm f)]

theorem bounded (a b c d : Bool) : pack a b c d<2^56 := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem tail (a b c d : Bool) (i : Int) (l : 56<i) :
    board a b c d i=false := by
  obtain ⟨j,rfl⟩ : ∃j : Nat,i=1+↑j := ⟨(i-1).toNat,by omega⟩
  rw [board,seedRow,Decade.east]
  exact Nat.testBit_lt_two_pow
    (Nat.lt_of_lt_of_le (bounded a b c d) (Nat.pow_le_pow_right (by decide) (by omega)))

-- These indices identify neutral witnesses. They are not part of a row.
private def index (a b c d : Bool) : Fin 28 :=
  if b && d then 8
  else if !a && b && !c then 7
  else if b || d then (if a && c then 5 else 17)
  else 0

theorem load (a b c d : Bool) : Rel 9 (start [a,b,c,d]) (board a b c d) := by
  apply sound (i:=index a b c d)
  cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel

end Rule30.Quick.Stop.Free.Port.Cadence.Independent
