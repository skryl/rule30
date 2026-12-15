import Rule30.CompassBellCrestGridSimulation
import Rule30.HiddenTileBufferRaw

/-!
A binary digit of the two operands selects exactly one Buffer
command. Its live incoming carry accounts for a possible extra D
in the cyclic tag tape. The next value of the carry is generated
by the same recurrence as the next extra D.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split.Grid.Borrow
open HiddenTile

def digit (m n : Nat) := Buffer.order (decide (n%2=1),decide (m%2=1))

theorem fold (m n : Nat) (e : Bool) :
    reduced m (n+e.toNat)=n/2+((digit m n).next e).toNat := by
  unfold digit Buffer.order Buffer.add Buffer.Command.next reduced
  by_cases a : m%2=1 <;> by_cases b : n%2=1 <;> cases e <;> simp [a,b] <;> omega

theorem test (m n : Nat) (e : Bool) (l : m=0) (u : n+e.toNat≤1) :
    (digit m n).next e=decide (0<n+e.toNat) := by
  subst m
  rcases (show n=0 ∨ n=1 by omega) with rfl|rfl <;> cases e <;> decide

def up (a : Input) (i : Nat) := a.m/2^i
def down (a : Input) (i : Nat) := a.n/2^i
def instruction (a : Input) (i : Nat) := digit (up a i) (down a i)
def carry (a : Input) : Nat → Bool
  | 0 => false
  | i+1 => (instruction a i).next (carry a i)

theorem advance (i : Nat) (u : Slots) :
    walk (i+1) u=half false (walk i u) := by
  induction i generalizing u with
  | zero => rfl
  | succ i ih => rw [walk,ih];rfl

theorem counts (a : Input) (i : Nat) :
    erase (walk i a.data)=Rise.pair (up a i) (down a i+(carry a i).toNat) := by
  induction i with
  | zero => simp [walk,a.erased,up,down,carry]
  | succ i ih =>
    rw [advance,commutes,ih,middleStep,fold,carry,instruction]
    simp only [up,down,Nat.pow_succ,Nat.div_div_eq_div_mul]

theorem reducedTest (a : Input) : up a a.h=0 ∧ down a a.h+(carry a a.h).toNat=(decide a.hit).toNat := by
  have h : up a a.h=0 := Nat.div_eq_of_lt a.left
  have y := counts a a.h
  rw [a.projected,h,Rise.pair,List.replicate_zero,List.nil_append] at y
  refine ⟨h,?_⟩
  have z := congrArg List.length y.symm
  by_cases p : a.hit <;> simpa [p] using z

theorem terminalBit (a : Input) : carry a (a.h+1)=decide a.hit := by
  obtain ⟨z,v⟩ := reducedTest a
  have r : down a a.h+(carry a a.h).toNat≤1 := by rw [v];cases decide a.hit <;> decide
  rw [carry,instruction,test _ _ _ z r,v]
  cases decide a.hit <;> decide

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split.Grid.Borrow
