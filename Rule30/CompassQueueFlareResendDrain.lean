import Rule30.CompassQueueFlareResendTrainResult

/-! The two-rule source starts with 010 or 011. Both append a zero.
One consumes the generated zero last. The other writes forever. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Resend.Drain

open Fast (Clock Top)
open Center.Reverse (word short tail crop)
open Center (word_bit)
open Port (Rest doubleLow)
open Ruler (frame)
set_option Elab.async false
variable {x : Row} {a : Int} {n i j k t u : Nat}

open Pulse (Word)
open Focus.Path (state)
open CTS (halted)
open Binary (age parse Move)

def program : CTS.Program where
  size := 2
  positive := by decide
  rules i := if i.val=0 then [true,false] else [false]

def input (b : Bool) := [false,true,b]
def source (b : Bool) := state program (input b)
def time (b : Bool) := Binary.elapsed program (input b)

theorem prefixSteps (b : Bool) :
    (source b 0).tape=input b ∧ (source b 1).tape=[true,b] ∧
    (source b 2).tape=[b,false] ∧
    time b 0=0 ∧ time b 1=3 ∧ time b 2=21 := by
  cases b <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem drain :
    (source false 3).tape=[false] ∧ (source false 4).tape=[] ∧
    time false 3=33 ∧ time false 4=57 := ⟨rfl,rfl,rfl,rfl⟩

theorem productive :
    (source true 2).tape=[true,false] ∧
    (source true 3).tape=[false,true,false] ∧ source true 4=source true 2 ∧
    time true 3=153 ∧ time true 4=177 := ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem step (b : Bool) (k : Nat) : source b (k+1)=CTS.next (source b k) :=
  Focus.Path.successor ..

theorem loop (k : Nat) : source true (k+4)=source true (k+2) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show k+1+4=k+4+1 by omega,show k+1+2=k+2+1 by omega,step,step true (k+2),ih]

theorem ongoing (k : Nat) : ¬halted (source true k) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases h : k<4
    · rcases show k=0 ∨ k=1 ∨ k=2 ∨ k=3 by omega with rfl|rfl|rfl|rfl <;>
        unfold halted <;> decide +kernel
    rw [show k=k-4+4 by omega,loop]
    exact ih _ (by omega)

theorem empty (k : Nat) : halted (source false k) ↔ 4≤k := by
  by_cases h : k<4
  · rcases show k=0 ∨ k=1 ∨ k=2 ∨ k=3 by omega with rfl|rfl|rfl|rfl <;>
      unfold halted <;> decide +kernel
  refine iff_of_true ?_ (by omega)
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (show 4≤k by omega)
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [←Nat.add_assoc,step,CTS.next,show (source false (4+m)).tape=[] from ih (by omega)]
    exact ih (by omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Resend.Drain
