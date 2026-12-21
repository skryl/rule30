import Rule30.ComplexityWindowSpan
import Rule30.ComplexityWindowVerify
import Rule30.BobbinRelayRailTwentyThreeParallelFieldLiftPassive

/-!
Finite Q rigidity, with no fixed field assumption across applications.
Even a single successful prewind is enough if it exceeds a linear bound.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

namespace Field.Lift.Window
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter

variable {a b : Ray} {n s k t : Nat} {x : Tape}

theorem equalWords (h : ∀ i, s ≤ i → i < s+k → a i = b i)
    (lo : s ≤ t) (hi : t+n ≤ s+k) : word a t n = word b t n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [word,word,ih (by omega),h _ (by omega) (by omega)]

/-- The required interval can start anywhere. Its phase need not be zero. -/
theorem segment (h : ∀ i, s ≤ i → i < s+(47*n+22) → ray x n i = clock i) :
    ∀ i ≤ n, Cycle (ray x i) 12 := by
  have p := Proof.verified
  have q : Span Proof.data.back (ray x n) s (47*n) := by
    intro t lo hi
    rw [equalWords h lo (by omega)]
    exact startAt p.arrival _
  exact fun i l => (inside p x n q i l).1

theorem single (h : walk (stack k) x n = stack k) (size : 47*n+22 ≤ 12*k) :
    ∀ i ≤ n, Cycle (ray x i) 12 := by
  rw [rays,←cropClock] at h
  apply segment (s:=0)
  intro i _ l
  simpa using sees h (i:=i) (by omega)

/-- Every affected bit returns for *any* number of clock periods. -/
theorem unchanged (h : walk (stack k) x n = stack k) (size : 47*n+22 ≤ 12*k)
    (j : Nat) : ∀i<n, reserve j x i=x i :=
  passive (single h size) j

theorem returns (h : walk (stack k) x n = stack k) (size : 47*n+22 ≤ 12*k) :
    Returns x n := by
  have cyc := single h size n (Nat.le_refl _)
  rw [rays,←cropClock] at h
  have e : ray x n=clock := by
    funext i
    induction i using Nat.strongRecOn with
    | ind i ih =>
      by_cases l : i < 12
      · simpa using sees h (i:=i) (by omega)
      have r := ih (i-12) (by omega)
      rw [←cyc (i-12),←initial (i-12),show i-12+12=i by omega] at r
      exact r
  intro j
  exact ⟨j,Nat.le_refl _,by rw [rays,e,cropClock]⟩

end Field.Lift.Window
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
