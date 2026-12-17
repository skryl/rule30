import Rule30.TrackQuorumBankSeparate

/-! A startup test with no taps, polarities, candidate words or
command history. Estimate one age from the diagonal, then check
one clipped orbit of the fixed header. Two further test lengths
leaves enough ticks to perform this check before the next test. -/
namespace Rule30.TrackQuorum.Bank
open Rotor.Front.Pair.Compass
open Pulse (Word)
open TrackLyric.West
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1700000

def estimate (p : CTS.Program) (f : Stream) (k : Nat) :=
  let t := date p k
  let d := Probe.top (Probe.record (restore p f) t) t
  (d-t/2-1)/period p

def test (p : CTS.Program) (f : Stream) (k : Nat) :=
  let t := date p k
  let n := estimate p f k
  decide (n≤8^k) && decide (full p still f t=replay p n t)

def first (p : CTS.Program) (f : Stream) (k : Nat) :=
  test p f k && (List.range k).all (fun j => !(test p f j))

variable {k : Nat} {w : Word}

theorem age (h : w.length≤k) : Queue.launch 0 w≤8^k := by
  rw [Queue.formula,Nat.pow_zero,Nat.one_mul]
  exact Nat.le_trans (TrackLyric.West.size w) (Nat.pow_le_pow_right (by decide) h)

theorem inRange (p : CTS.Program) (h : w.length≤k) : Probe.extent p w≤date p k := by
  have a := Nat.mul_le_mul_left (period p) (age h)
  have b := Nat.le_mul_of_pos_right (period p) (Nat.pow_pos (n:=k) (by decide : 0<8))
  have c := positive p
  rw [Probe.extent,Queue.stamp,←period,date]
  omega

theorem measured (p : CTS.Program) (h : w.length≤k) :
    estimate p (trace p w) k=Queue.launch 0 w := by
  have a := inRange p h
  have l : Probe.size (date p k) (Probe.extent p w)≤date p k := by unfold Probe.size;omega
  have e := Probe.edge p w
  rw [estimate,trace,pair,Probe.trace,Probe.top_at (Probe.occupied e a) (Probe.bound e) l]
  have v : Probe.size (date p k) (Probe.extent p w)-date p k/2-1=
      period p*Queue.launch 0 w := by
    rw [Probe.size,Probe.extent,Queue.stamp,←period,date];omega
  rw [v,Nat.mul_div_cancel_left _ (positive p)]

theorem tested (p : CTS.Program) (w : Word) (k : Nat) :
    test p (trace p w) k=true ↔ w.length≤k := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq,image]
  constructor
  · rintro ⟨h,g⟩
    exact Nat.le_of_not_gt fun b => distinct p b h g
  intro h
  rw [measured p h]
  exact ⟨age h,rfl⟩

theorem firstHit (p : CTS.Program) (w : Word) (k : Nat) :
    first p (trace p w) k=true ↔ k=w.length := by
  rw [first,Bool.and_eq_true,tested,List.all_eq_true]
  constructor
  · rintro ⟨a,b⟩
    by_cases e : w.length<k
    · have z := b w.length (List.mem_range.mpr e)
      rw [(tested ..).mpr (Nat.le_refl _)] at z
      contradiction
    omega
  rintro rfl
  refine ⟨Nat.le_refl _,fun j h => ?_⟩
  have v := List.mem_range.mp h
  rw [Bool.not_eq_true',Bool.eq_false_iff,Ne,tested];omega

theorem duration (p : CTS.Program) {n : Nat} (l : n≤8^k) :
    period p*n+1+date p k≤2*date p k := by
  have a := Nat.mul_le_mul_left (period p) l
  have b := Nat.le_mul_of_pos_right (period p) (Nat.pow_pos (n:=k) (by decide : 0<8))
  have c := positive p
  unfold date;omega

theorem schedule (p : CTS.Program) (k : Nat) :
    3*date p k<date p (k+1) ∧ 3*date p k<Clock.boot p k := by
  have b := Nat.le_mul_of_pos_right (period p) (Nat.pow_pos (n:=k) (by decide : 0<8))
  have c := positive p
  rw [date,date,Nat.pow_succ,Clock.boot,Nat.mul_add (period p) 1,Nat.mul_one,
    ←Nat.mul_assoc (period p),←Nat.mul_assoc (period p)]
  omega

end Rule30.TrackQuorum.Bank
