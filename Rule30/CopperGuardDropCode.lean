import Rule30.CopperGuardDropArrival

/-!
At every ordinary offset from a genuine launch, the moving head
carries the original head bit up to one fixed polarity. This holds
even when the opening is one ordinary tick after the complement.
Only the moving interpretation uses the polarity calibration.
-/
namespace Rule30.Copper.GuardDrop
open Rotor.Front.Pair.Compass
open GuardRetry
open GuardFork (Socket)
open Queue.Tower.Sentry.Canal (Lower hit)
open Queue.Binary (age body)
open Ruler (frame)

open Pulse (Word)

def ray (n i : Nat) := (clock n).tap (i+1)
def field (n i u : Nat) := (clock n).row (bias n+2^i+2^(i+1)*u)
def polarity (n i d : Nat) := frame (field n i 0) d (ray n i)
def physicalBit (n i s : Nat) :=
  voltage n i s == polarity n i (s-tick n false i)

variable (n i : Nat)

theorem suffix (h : i≤count n) (j : Int) (l : (clock n).tap (i+1)≤j) :
    frame (GuardRetry.seed n (input false)) (tick n false i) j=
      (clock n).row (bias n+age i (current false i).tape) j := by
  have r : (socket n).ray≤j := by
    rcases Nat.eq_or_lt_of_le h with rfl|v
    · exact l
    exact Int.le_trans (Int.le_of_lt ((clock n).decreasing (Nat.succ_lt_succ v))) l
  rw [Ruler.same (GuardRetry.above n (input false)) _ _ r]
  change frame ((clock n).row (entry n (input false))) ((clock n).P*stamp false i) j=_
  rw [←(clock n).add,entry,Nat.add_assoc,GuardRetry.absolute]

theorem extended (h : i≤count n) (d : Nat) :
    voltage n i (tick n false i+d)=
      frame ((clock n).row (bias n+age i (current false i).tape)) d (ray n i) := by
  change frame (initialRow n false) _ ((clock n).tap (i+1)-(socket n).station)=_
  rw [GuardRetry.physical,Ruler.add]
  exact Ruler.same (suffix n i h) _ _ (Int.le_refl _)

theorem carried (u d : Nat) :
    frame (field n i u) d (ray n i)=(polarity n i d ^^ decide (u%2=1)) := by
  have e (j : Int) (l : ray n i<j) : field n i u j=field n i 0 j := by
    rw [field,field,Nat.mul_zero,Nat.add_zero]
    exact (clock n).periodic _ _ u _ l
  have g : field n i u (ray n i)=(field n i 0 (ray n i) ^^ decide (u%2=1)) := by
    simp only [field,ray,Nat.mul_zero,Nat.add_zero]
    exact (clock n).stride _ _ _
  cases a : decide (u%2=1) with
  | false =>
    rw [a,Bool.xor_false] at g
    rw [Bool.xor_false]
    apply Ruler.same (a:=ray n i) _ _ _ (Int.le_refl _)
    intro j l
    by_cases w : j=ray n i
    · rw [w,g]
    exact e _ (by omega)
  | true =>
    rw [a,Bool.xor_true] at g
    have b : Rightmost (field n i u) (field n i 0) (ray n i) := by
      refine ⟨?_,e⟩
      rw [g];simp
    rw [Bool.xor_true]
    exact Bool.eq_not_of_ne (Ruler.front b d).1

theorem genuine (h : i≤count n) (s : Nat) (l : tick n false i≤s)
    (b : Bool) (w : Word) (a : (current false i).tape=b::w) :
    physicalBit n i s=b := by
  let d := s-tick n false i
  have p := extended n i h d
  rw [show tick n false i+d=s by unfold d;omega,a,GuardMarch.phase,←Nat.add_assoc] at p
  rw [physicalBit,p,←field,carried]
  change ((polarity n i d ^^ _) == polarity n i d)=_
  cases b <;> cases polarity n i d <;> simp [Bool.toNat] <;> omega

end Rule30.Copper.GuardDrop
