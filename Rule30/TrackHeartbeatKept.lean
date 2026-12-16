import Rule30.TrackHeartbeatEdge

namespace Rule30.TrackHeartbeat
open Ruler (frame)
set_option maxRecDepth 8192
set_option Elab.async false

/-! Two finite traces suffice for a concrete false report.
Kept bounds the later of the two samples in each comparison. -/

def Kept (x : Row) (a : Int) (p T H : Nat) :=
  ∀t,T≤t → t+p≤H → run x (t+p) a=run x t a

variable {x : Row} {a b : Int} {p T H : Nat}

theorem Kept.repeat (h : Kept x a p T H) (i t : Nat) (e : T+p*i+t≤H) :
    run x (T+p*i+t) a=run x (T+t) a := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.mul_succ] at e ⊢
    rw [show T+(p*i+p)+t=T+p*i+t+p by omega,h _ (by omega) (by omega),ih (by omega)]

theorem Kept.lock (h : Kept x a p T H) {i j : Nat} (q : Nat) (l : i<j)
    (t : Nat) (bound : T+p*q*j+t≤H) :
    run x (T+p*q*i+t) a=run x (T+p*q*j+t) a := by
  rw [Nat.mul_assoc] at bound
  rw [Nat.mul_assoc,Nat.mul_assoc p q j]
  have := Nat.mul_le_mul_left p (Nat.mul_le_mul_left q (Nat.le_of_lt l))
  exact (h.repeat _ _ (by omega)).trans (h.repeat _ _ bound).symm

def Agree (x : Row) (s t H : Nat) (i : Int) :=
  ∀r,t+r≤H → run x (s+r) i=run x (t+r) i

theorem inside {s t : Nat} (l : Agree x s t H a) (r : Agree x s t H b)
    (f : ∀i,a<i → i<b → run x s i=run x t i) :
    ∀i,a≤i → i≤b → Agree x s t H i := by
  intro i p q u v
  induction u generalizing i with
  | zero =>
    by_cases g : i=a
    · subst i;exact l 0 v
    by_cases h : i=b
    · subst i;exact r 0 v
    exact f i (by omega) (by omega)
  | succ u ih =>
    by_cases g : i=a
    · subst i;exact l _ v
    by_cases h : i=b
    · subst i;exact r _ v
    have w : t+u≤H := by omega
    rw [←Nat.add_assoc,←Nat.add_assoc t,run,run,step,step,ih _ (by omega) (by omega) w,
      ih i p q w,ih _ (by omega) (by omega) w]

end Rule30.TrackHeartbeat
