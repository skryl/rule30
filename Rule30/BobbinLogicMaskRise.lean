import Rule30.BobbinLogicMask

/-! At phase four a non-three high other than one gives a fresh additional
one on every third sweep. Thus a negative reply grows without bound. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Reel
open Drift (Sends)
set_option Elab.async false

def step (x : Digit) : Tape := if x = 1 then [1] else [1,x]
def rise (w : Tape) := w.flatMap step

theorem step_ok (x : Digit) (a : Spool.allowed false x = true) :
    check [4,4,4] [x] [4,4,4] (step x) = true ∧ Spool.safe false (step x) ∧
    count (step x) = count [x] ∧ (step x).length = 1 + count [x] := by
  decide +revert +kernel

theorem count_append (u v : Tape) : count (u ++ v) = count u + count v := by
  rw [count,List.filter_append,List.length_append]
  rfl

theorem rise_ok {w : Tape} (a : Spool.safe false w) :
    Sends [4,4,4] w [4,4,4] (rise w) ∧ Spool.safe false (rise w) ∧
    count (rise w) = count w ∧ (rise w).length = w.length + count w := by
  induction w with
  | nil => exact ⟨Drift.Sends.empty _,rfl,rfl,rfl⟩
  | cons x w ih =>
    rw [Spool.safe,List.all_cons,Bool.and_eq_true] at a
    obtain ⟨b,c,d,e⟩ := step_ok x a.1
    obtain ⟨g,h,i,j⟩ := ih a.2
    rw [rise,List.flatMap_cons,←rise]
    refine ⟨(sound b).join g,?_,?_,?_⟩
    · rw [Spool.safe,List.all_append,c,h]; rfl
    · rw [count_append,d,i]
      exact (count_append [x] w).symm
    · rw [List.length_append,e,j,List.length_cons,show count (x::w) = _ from count_append [x] w]
      omega

theorem increments {w : Tape} (a : Spool.safe false w) (n : Nat) :
    (turns ⟨4,w⟩ (3*n)).ones.length = w.length + n*count w := by
  induction n generalizing w with
  | zero => simp [turns]
  | succ n ih =>
    obtain ⟨k,b,c,d⟩ := rise_ok a
    have h : turns ⟨4,w⟩ 3 = ⟨4,rise w⟩ := by rw [Spool.held k.1]; exact congrArg _ k.2
    rw [Nat.mul_succ,Nat.add_comm (3*n),turns.add,h,ih b,c,d,Nat.succ_mul]
    omega

variable {s : State} {b : Bool}

theorem chosen.grows (h : chosen false s) (n : Nat) :
    n ≤ (turns s (3*n)).ones.length := by
  obtain ⟨p,w⟩ := s
  change p=4 ∧ Spool.safe false w ∧ 0 < count w at h
  obtain ⟨rfl,a,e⟩ := h
  rw [increments a]
  exact Nat.le_trans (Nat.le_mul_of_pos_right n e) (Nat.le_add_left ..)

theorem chosen.verdict (h : chosen b s) : drains s ↔ b = true := by
  cases b with
  | true => exact iff_of_true ⟨0,h⟩ rfl
  | false =>
    simp only [Bool.false_eq_true,iff_false]
    rintro ⟨n,e⟩
    have f : ∀ j, (turns s (n+j)).ones = [] := by
      intro j
      induction j with
      | zero => exact e
      | succ j ih => rw [Nat.add_succ,turns,turn,ih,send.nil]
    have g := h.grows (n+1)
    rw [show 3*(n+1) = n + (2*n+3) by omega,f,List.length_nil] at g
    omega

end Rule30.ForwardLoom.Bobbin.Fifo.Reel
