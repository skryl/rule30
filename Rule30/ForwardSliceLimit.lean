import Rule30.ForwardSliceCausal

/-!
The direct route uses periodic repetitions. An observer that falls
arbitrarily far behind the unit-speed front cannot cover all the
*original* pop samples on a fixed input-independent path. Already
the second launch may require a fixed ray arbitrarily late.
-/
namespace Rule30.ForwardSlice
open Rotor.Front.Pair.Compass
open Queue (code panel repeatOne)
open ForwardQueue (zeros)

def FallsBehind (d : Walk) := ∀ k, ∃ n, ∀ t≥n, k≤d t

def nextLaunch (n : Nat) := Queue.cost repeatOne 0 true (zeros n)
def secondTick (n : Nat) := (panel repeatOne).P*(nextLaunch n+2^3)

theorem actualSecond (n : Nat) :
    (panel repeatOne).after ((code repeatOne).row (true::zeros n)) (nextLaunch n)=
      Queue.install repeatOne 3 (zeros n++[true]) := by
  rw [Queue.encoded,nextLaunch,Queue.result]
  rfl

theorem unbounded (n : Nat) : n<secondTick n := by
  have h : 2^n ≤ 2^(3+3*n) := Nat.pow_le_pow_right (by decide) (by omega)
  have v : n<2^n := Nat.lt_two_pow_self
  have y := (panel repeatOne).e.positive (panel repeatOne).i
  have x : 0<(panel repeatOne).P := y
  have s : nextLaunch n=1+2^(3+3*n)*6 := by
    rw [nextLaunch,Queue.cost,Queue.limit,zeros,List.length_replicate]
    rfl
  rw [secondTick,s]
  exact Nat.lt_of_lt_of_le (by omega : n<1+2^(3+3*n)*6+2^3) (Nat.le_mul_of_pos_left _ x)

/-- For every fixed extra sensor width the nominal sample is
strictly beyond the window once the first tail is long enough. -/
theorem misses {d : Walk} (h : FallsBehind d) (a : Int) (width : Nat) :
    ∃ N, ∀ n≥N,
      site a d (secondTick n)+width < (panel repeatOne).tap 4+↑(secondTick n) := by
  obtain ⟨N,g⟩ := h ((a+width-(panel repeatOne).tap 4).toNat+1)
  refine ⟨N,fun n z => ?_⟩
  have v := g (secondTick n) (Nat.le_trans z (Nat.le_of_lt (unbounded n)))
  unfold site
  omega

theorem lateReplica (width : Nat) :
    ∃ N, ∀ n≥N,
      site (Queue.stop repeatOne) lag (secondTick n)+width <
        (panel repeatOne).tap 4+↑(secondTick n) :=
  misses reaches _ _

/-- The route can even contain the required bit *before* the
corresponding pop, with arbitrarily large separation in time. -/
theorem earlier (gap : Nat) :
    ∃ N, ∀ n≥N,
      let k := depth repeatOne 4
      let x := (code repeatOne).row (true::zeros n)
      let a := Queue.stop repeatOne
      let t := secondTick n
      slot k t+gap<t ∧
        route x a (slot k t)=run x t ((panel repeatOne).tap 4+↑t) := by
  refine ⟨span (depth repeatOne 4+1)+gap,fun n z => ?_⟩
  have l := (block (depth repeatOne 4) (secondTick n)).2
  have b := unbounded n
  dsimp only
  refine ⟨by omega,?_⟩
  have e := direct (padded repeatOne (true::zeros n)) (depth repeatOne 4) (secondTick n)
  rw [(boundary repeatOne 4).2,visit,Ruler.frame] at e
  exact e

end Rule30.ForwardSlice
