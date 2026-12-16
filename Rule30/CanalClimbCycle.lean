import Rule30.CanalClimbTable

/-! Any ordinary orbit with this terminal header must have completed
three successive fresh links per preceding sixteen ticks. -/
namespace Rule30.CanalClimb
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet Ancestry

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem checked : ∀ i : Fin 16, let k := i.val
    lag k ≤ lag (k+1) ∧ lag (k+1) ≤ lag k+1 ∧
    valid (stage k) (stage (k+1)) (decide (lag k<lag (k+1))) (CanalClimb.guess k)=true :=
  by decide +kernel

variable {x : Row} {d : Int} {t k n : Nat}

theorem history (h : (stage 0).At (run x t) d) (e : k≤16) (u : k≤t) :
    (stage k).At (run x (t-k)) (d-41*↑(lag k)) := by
  induction k with
  | zero => simpa [lag] using h
  | succ k ih =>
    have m := ih (by omega) (by omega)
    rw [show t-k=t-(k+1)+1 by omega,run] at m
    obtain ⟨a,b,c⟩ := checked ⟨k,by omega⟩
    dsimp only at a b c
    have g := prior c m
    rw [show (if decide (lag k<lag (k+1)) then d-41*↑(lag k)-41
          else d-41*↑(lag k))=d-41*↑(lag (k+1)) by
      split <;> simp only [decide_eq_true_eq] at * <;> omega] at g
    exact g

theorem turnback (h : (stage 0).At (run x (t+16)) d) :
    (stage 0).At (run x t) (d-123) := by
  have m := history h (k:=16) (by decide) (by omega)
  rw [Nat.add_sub_cancel,show 41*↑(lag 16)=(123:Int) by decide] at m
  exact m

theorem earlier (h : (stage 0).At (run x (t+16*n)) d) :
    (stage 0).At (run x t) (d-123*↑n) := by
  induction n generalizing d with
  | zero => simpa using h
  | succ n ih =>
    rw [show t+16*(n+1)=t+16*n+16 by omega] at h
    have v := ih (turnback h)
    rwa [show d-123-123*↑n=d-123*↑(n+1:Nat) by omega] at v

theorem through (h : (stage 0).At (run x (16*n)) (d+123*↑n)) (u : k≤n) :
    (stage 0).At (run x (16*k)) (d+123*↑k) := by
  rw [show 16*n=16*k+16*(n-k) by omega] at h
  have v := earlier h
  rwa [show d+123*↑n-123*↑(n-k:Nat)=d+123*↑k by omega] at v

end Rule30.CanalClimb
