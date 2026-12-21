import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayCutoffClock

/-!
The full observation on every input count follows from a finite
set of tests on the same raw row. One successful table serves any
smaller cutoff by shortening its quiet start.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 65536

namespace Field.Pair.Prime.SixPulse.Command.Cutoff
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)
open Trio.Logic (Prefix)
open Horizon

variable {x y s : Tape} {n i j k m l t : Nat} {a : Fin 5} {b d : Bool}

variable {c : Terminal}

namespace Terminal

def launch (c : Terminal) (k : Nat) := (c.cells (c.periods k)).testBit
def atScore (c : Terminal) (k i : Nat) :=
  if i≤c.periods k then c.sample (c.periods k-i) else c.idle

theorem brief {w z u : Nat} (hw : 2≤w) (h : Horizon.Seen x n t u) (l : m≤t)
    (e : Window x n w z.testBit) :
    Window (steps x m) n w (shift w m u z).testBit := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l
  exact shift_ok hw h.split.1 e

/-- The date does not depend on the live count i. If the count is
larger than the number of clock periods needed by the terminal,
the marker is too late to influence any of the specified cells. -/
theorem Works.read (a : c.Works k) {len : Nat} (safe : c.ticks k≤len)
    (h : Horizon.Seen x n (12*i+len) (Thirty.withTail i Thirty.marker))
    (e : Window x n c.width (c.launch k)) :
    Window (steps x (c.ticks k)) n c.width (c.atScore k i).testBit := by
  obtain ⟨r,p⟩ := Horizon.separate h (Thirty.fits i)
  have q := (Thirty.seen _ _ _).mp r
  rw [atScore]
  split
  next u =>
    have d : i+(c.periods k-i)=c.periods k := by omega
    have b := a.advance (j:=c.periods k-i) q (by omega)
      (show Window x n c.width (c.cells (i+(c.periods k-i))).testBit from by rw [d];exact e)
    have l := safe
    unfold ticks at l
    rw [ticks,show 12*c.periods k+c.phase=12*i+(12*(c.periods k-i)+c.phase) by omega,steps_add]
    exact brief a.wide p (by omega) b
  next u =>
    obtain ⟨j,v⟩ := Nat.exists_eq_add_of_le (show c.periods k+1≤i by omega)
    rw [v,Nat.add_assoc] at q
    have b := a.advance (j:=0) q.split.1 (by omega) e
    rw [ticks,steps_add]
    exact brief a.wide ((Thirty.seen _ _ _).mpr q.split.2.split.1) a.short b

def check (c : Terminal) (k : Nat) (test : Bool → Nat → Bool) :=
  decide (2≤c.width ∧ c.phase≤12 ∧ c.ticks k≤2100) &&
  (List.range (c.periods k)).all c.marches &&
  test true c.idle &&
  (List.range (c.periods k+1)).all (fun i => test (decide (i≤c.spare)) (c.sample i))

theorem passes {test : Bool → Nat → Bool} (v : c.check k test=true) (u : l≤k) :
    c.Works l ∧ ∀i,test (decide (l≤i)) (c.atScore l i)=true := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at v
  obtain ⟨⟨⟨⟨w,r,z⟩,nexts⟩,idle⟩,samples⟩ := v
  refine ⟨Works.shorten (k:=k) ⟨w,r,z,nexts⟩ u,fun i => ?_⟩
  rw [atScore]
  split
  next h =>
    unfold periods at *
    rw [show decide (l≤i)=decide (l+c.spare-i≤c.spare) by
      by_cases e : l≤i
      · rw [decide_eq_true e,decide_eq_true (by omega : l+c.spare-i≤c.spare)]
      rw [decide_eq_false e,decide_eq_false (by omega : ¬l+c.spare-i≤c.spare)]]
    exact samples _ (by omega)
  next h =>
    unfold periods at h
    rw [decide_eq_true (by omega : l≤i)]
    exact idle

end Terminal

end Field.Pair.Prime.SixPulse.Command.Cutoff
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
