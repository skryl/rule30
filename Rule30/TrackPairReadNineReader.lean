import Rule30.TrackPairReadNineState

/-! The finite reader agrees with the regular expression at every
tick on every stream, independently of any Rule 30 hypothesis. -/
namespace Rule30.TrackPairRead.Nine.Reader
open Single.Reader (zeros ready)
set_option Elab.async false
set_option maxHeartbeats 2200000

variable (f : Nat → Bool)

def model (t : Nat) := compress (zeros f t) (ready f t) (last f t)

def state : Nat → State
  | 0 => .cold 0
  | t+1 => (transition (state t) (f t)).1

def hit (t : Nat) := (transition (state f t) (f t)).2

def finish (t : Nat) :=
  if f t then false else ready f t && last f t && decide (zeros f t=1)

theorem stored (t : Nat) : state f t=model f t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [state,ih,model,model,zeros,ready,last]
    cases h : f t
    · rw [zero]
      rfl
    rw [one,stop,h,Bool.true_and]
    rfl

theorem output (t : Nat) : hit f t=finish f t := by
  rw [hit,stored,model,finish]
  cases h : f t
  · rw [zero]
    rfl
  rw [one]
  rfl

theorem stopReady {t : Nat} (a : stop f t=true) :
    f t=true ∧ decide (2≤zeros f t)=true := by
  simp only [stop,Bool.and_eq_true,decide_eq_true_eq] at a
  exact ⟨a.1.1,decide_eq_true (by omega)⟩

theorem old (v : Nat) :
    finish f (v+2)=true ↔ stop f v=true ∧ f (v+1)=false ∧ f (v+2)=false := by
  rw [finish,zeros,ready,last]
  cases a : f (v+2) with
  | true => simp
  | false =>
    cases b : f (v+1) with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true,if_false,Bool.and_eq_true,decide_eq_true_eq,
        and_true]
      rw [zeros,ready,last]
      cases c : f v
      · simp [stop,c]
      simp only [if_true,decide_eq_true_eq,and_true]
      exact ⟨fun h => h.2,fun h => ⟨of_decide_eq_true (stopReady f h).2,h⟩⟩

theorem atTick (t : Nat) : hit f t=true ↔ alarm f t := by
  rw [output]
  match t with
  | 0 => simp [alarm,finish,ready]
  | 1 =>
    simp only [alarm,finish,ready,zeros]
    cases h : f 0 <;> cases b : f 1 <;> simp
  | v+2 =>
    rw [old,alarm,Nat.add_sub_cancel,ended]
    simp

end Rule30.TrackPairRead.Nine.Reader
