import Rule30.PentaMirrorDriftBrick

/-! All possible occurrences of the raw launch word, including
across chunk boundaries and after either value was written. -/
namespace Rule30.Penta.Mirror.Drift
set_option Elab.async false
set_option maxRecDepth 4096

def wake := 108780566

def special (a : Kind) := a = .landing false ∨ a = .tile true

instance (a : Kind) : Decidable (special a) := by unfold special;infer_instance

def scan (fire : Bool) (v : Nat) : Nat → Bool
  | 0 => true
  | n+1 => ((v % 2^27 == wake) == (fire && (n == 0))) &&
      scan fire (v >>> 1) n

theorem tested (b : Bool) (v n : Nat) (h : scan b v n=true) (j : Nat) (l : j<n) :
    (v >>> j)%2^27=wake ↔ b=true ∧ j+1=n := by
  induction n generalizing v j with
  | zero => omega
  | succ n ih =>
    rw [scan,Bool.and_eq_true] at h
    cases j with
    | zero =>
      simp only [Nat.shiftRight_zero,Nat.zero_add,Nat.succ.injEq]
      rw [←beq_iff_eq,beq_iff_eq.mp h.1,Bool.and_eq_true,beq_iff_eq]
      simp [eq_comm]
    | succ j =>
      have e := ih _ h.2 j (by omega)
      rw [←Nat.shiftRight_add,show 1+j=j+1 by omega] at e
      simpa using e

set_option maxHeartbeats 6000000 in
theorem check (t : Fin 17) (a : Kind) :
    scan (decide (t.val=1 ∧ special a)) (padded t.val a) (width a)=true := by
  cases a with
  | landing b | tile b => cases b <;> decide +revert +kernel
  | _ => decide +revert +kernel

theorem launch (t : Nat) (a : Kind) {j : Nat} (l : j<width a) :
    (padded t a >>> j)%2^27=wake ↔ t%17=1 ∧ special a ∧ j+1=width a := by
  have h := check ⟨t%17,by omega⟩ a
  have e := period (t%17) t a (by omega)
  have v : padded (t%17) a=padded t a := by rw [padded,padded,e.1,e.2]
  simp only [v] at h
  rw [tested _ _ _ h _ l,decide_eq_true_eq,and_assoc]

end Rule30.Penta.Mirror.Drift
