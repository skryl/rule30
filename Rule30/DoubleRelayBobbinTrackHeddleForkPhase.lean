import Rule30.DoubleRelayBobbinTrackHeddleRippleNand
import Rule30.DoubleRelayBobbinTrackHeddleSettlePort

/-! A high value at a registered return cannot disappear from a run
which starts in Ripple's 17-site waiting window. This allows positive
and negative results to be certified by finite future windows. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Heddle.Fork
open Center.Reverse (word short)
open Ripple (Guard Launch visit fired First)
open Packet
set_option Elab.async false
set_option maxHeartbeats 950000
set_option maxRecDepth 5000

variable {x : Row} {n : Nat}

theorem monotone (h : Guard x) (n : Nat) (p : visit x n 2=true) :
    visit x (n+1) 2=true := by
  induction n generalizing x with
  | zero => exact Bool.noConfusion (h.low.1.symm.trans p)
  | succ n ih =>
    have r := h.step.2
    rw [visit,show 11*(n+1)=11+11*n by omega,run_add] at p
    rw [visit,show 11*(n+1+1)=11+11*(n+1) by omega,run_add]
    split at r
    · have e := r.trace (11*n)
      have d := r.trace (11*(n+1))
      by_cases l : n<2
      · rcases (show n=0 ∨ n=1 by omega) with rfl|rfl <;>
          exact Bool.noConfusion (e.symm.trans p)
      rw [Ripple.rising,if_neg (by omega),if_neg (by omega),Hold.out,
        show 11*(n+1)%11=0 by omega] at d
      exact d
    exact ih r p

theorem previous (h : Guard x) (p : visit x n 2=false) (m : Nat) (l : m≤n) :
    visit x m 2=false := by
  induction n with
  | zero => rw [show m=0 by omega];exact p
  | succ n ih =>
    by_cases k : m=n+1
    · rw [k];exact p
    apply ih _ (by omega)
    exact Bool.eq_false_iff.mpr (fun g => Bool.noConfusion (p.symm.trans (monotone h _ g)))

/-- A second waiting window certifies that all intervening tests were quiet. -/
theorem prior (h : Guard x) (q : Guard (visit x n)) :
    ∀ i<n, fired (visit x i)=false := by
  apply h.silent.mpr
  have g := q.low.2.2
  rw [visit,←run_add,show 11*n+22=11*(n+2) by omega] at g
  intro i l
  exact previous h (n:=n+2) g i (by omega)

theorem locked (h : Guard x) (p : Hold.Safe (visit x n) false) :
    ∀ i,fired (visit x i)=false := by
  intro i
  apply (h.silent (n:=i+1)).mpr _ i (by omega)
  intro j l
  have q := p.trace (11*j)
  rw [sample,visit,←run_add,show 11*n+11*j=11*(n+j) by omega,Hold.out,
    show 11*j%11=0 by omega] at q
  exact previous h (n:=n+j) q j (by omega)

theorem fixed {z : Nat} (h : Ready x) (p : Has x 2 34 z)
    (e : 2+4*(z%2^34) ∈ Hold.field false 0) : Hold.Safe x false := by
  refine ⟨h,?_⟩
  change word x 0 36 ∈ Hold.field false 0
  rw [word,word.eq_2,show (0+1:Int)=1 by decide,show (1+1:Int)=2 by decide,
    h.2.2.1,h.2.2.2,Ripple.packed p]
  simp only [Bool.toNat_false,Bool.toNat_true,Nat.zero_add,Nat.mul_add,←Nat.mul_assoc]
  exact e

end Rule30.DoubleRelay.Bobbin.Track.Heddle.Fork
