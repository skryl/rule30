import Rule30.SuccinctTernaryMeterFlow
import Rule30.BobbinLogicTailPrimeWeightReset
import Rule30.BobbinLogicTailPrimeWeightSix

/-!
A pulse count controls a later addition, which can write back into
the pulse train. The zero switch clips counts above five. It passes
the actual marker onward and leaves the following tape intact.
-/
namespace Rule30.Succinct.Ternary
open RingScan
open ForwardLoom.Bobbin.Relay
open Rail.Profile.TwentyThree.ArrayBit.Parallel
open Field Field.Pair Field.Pair.Prime
open Rail.Profile.Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open SelectMap
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000

namespace Meter.Feedback
open Weight (State Op)
variable {x s : Tape} {n i : Nat} {a : Fin 5}

def reset (s : Tape) := Weight.reset (Weight.Six.load ((Op.pin false).load s))

def choice (i : Nat) : Fin 3 := if i=0 then 1 else 0

def send (b : Bool) (s : Tape) :=
  reset (tape (group (triple b true true)) (reserve 11492 s))

def take (i : Nat) (b : Bool) := decide (i=0) && b
def next (i : Nat) (b : Bool) := min i 5+(take i b).toNat
def marker (i : Nat) (b : Bool) : Fin 3 := if take i b then 2 else 1

theorem clipped (l : 2≤n) (h : State x n i 4) (d : drop x n=Weight.Six.load s) :
    State (steps x 184) (n+264) (min i 5) (if i=0 then 3 else 1) ∧
    drop (steps x 184) (n+264)=s := by
  by_cases e : i<6
  · rw [Nat.min_eq_left (by omega)]
    exact Weight.Six.step (i:=⟨i,e⟩) l h d
  rw [Nat.min_eq_right (by omega),if_neg (by omega)]
  rw [show i=6+(i-6) by omega] at h
  exact Weight.Six.saturated l h d

theorem convert (l : 2≤n) (h : State x n i a) (d : drop x n=reset s) :
    State (steps x 7096) (n+10042) (min i 5) (Ternary.state (choice i)) ∧
    drop (steps x 7096) (n+10042)=s := by
  obtain ⟨r,t⟩ := Weight.restart l h d
  obtain ⟨u,v⟩ := clipped (by omega) r t
  have p := (Op.pin false).step (by omega) u v (Nat.zero_le _)
  have eq : (Op.pin false).next (if i=0 then 3 else 1)=Ternary.state (choice i) := by
    cases i <;> rfl
  rw [←steps_add,←steps_add,eq] at p
  exact p

theorem rule (i : Nat) (b : Bool) :
    out (choice i) (triple b true true)=marker i b ∧
    flag (marker i b)=(take i b).toNat := by
  cases i <;> cases b <;> simp [choice,marker,take] <;> decide +kernel

theorem branch (b : Bool) (l : 2≤n) (h : State x n i a) (d : drop x n=send b s) :
    State (steps x 145000) (n+205176) (next i b) (Ternary.state (marker i b)) ∧
    drop (steps x 145000) (n+205176)=s := by
  rw [send] at d
  obtain ⟨r,t⟩ := convert l h d
  have p := receive (choice i) (triple b true true)
  rw [(rule i b).1,(rule i b).2] at p
  have q := Weight.move (d:=11492) (r:=next i b) p (by omega) r t (by unfold next;omega)
  rw [←steps_add,show 7096+12*11492=145000 by decide,show n+10042+195134=n+205176 by omega] at q
  exact q

end Meter.Feedback
end Rule30.Succinct.Ternary
