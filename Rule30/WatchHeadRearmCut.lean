import Rule30.WatchHeadRearmWall

/-! The optional finite version of the same receiver. The western
insert enables n active rounds followed by ordinary idle rounds. All
eastern cells evolve identically to an always-active receiver until
the cutoff. A physical detector then remains dark unconditionally. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Rearm
open Watched.Control (push shove pairs ground clock two)

def untilRound (n : Nat) : Modes := fun j => decide (j<n)

theorem rail (s : Modes) (t : Nat) :
    west s t=shove (west s (t+1)) (pulse s t) := by
  have a (i : Nat) : trace s i t=pairs (west s (t+1)) (pulse s t,false) i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [trace,pairs,ih];rfl
  funext i
  exact congrArg Prod.fst (a i)

private theorem coast (n t : Nat) : pulse (untilRound n) (20*n+t)=clock t := by
  have a : ∀ p : Fin 20, signal false p.val=clock p.val := by decide +kernel
  have b := a ⟨t%20,by omega⟩
  simp only [clock,show t%20%10=t%10 by omega] at b
  rw [pulse,untilRound,decide_eq_false (by omega : ¬(20*n+t)/20<n),
    show (20*n+t)%20=t%20 by omega]
  exact b

theorem coast_west (n t : Nat) : west (untilRound n) (20*n+t)=ground t := by
  have a (i u : Nat) : trace (untilRound n) i (20*n+u)=
      pairs (ground (u+1)) (clock u,false) i := by
    induction i generalizing u with
    | zero => rw [trace,pairs,coast]
    | succ i ih =>
      rw [trace,pairs,ih u,show 20*n+u+1=20*n+(u+1) by omega,ih (u+1)]
      have e := congrFun (Watched.Control.restore (u+1)) i
      rw [shove] at e
      rw [e]
  rw [← Watched.Control.restore t]
  funext i
  exact congrArg Prod.fst (a i t)

private theorem earlier {s : Modes} {t : Nat} (k : Nat)
    (h : west s (t+2*k)=ground 0) (i : Nat) :
    west s t (i+31*k)=ground 0 i := by
  induction k generalizing t i with
  | zero => rw [show t+2*0=t by omega] at h;rw [h];rfl
  | succ k ih =>
    rw [show t+2*(k+1)=t+1+1+2*k by omega] at h
    rw [rail s t,rail s (t+1),show i+31*(k+1)=i+31+31*k by omega]
    exact two (ih h) _ _ _

theorem cutoff_exterior (n i : Nat) :
    west (untilRound n) 0 (i+310*n)=ground 0 i := by
  rw [show 310*n=31*(10*n) by omega]
  exact earlier (10*n) (by rw [show 0+2*(10*n)=20*n+0 by omega,coast_west]) i

variable {x y : Row} {n : Nat}

theorem cutoff_dark (h : Armed x (untilRound n)) (t : Nat) (e : 20*n≤t) :
    ¬detector.fires (run x t) := by
  rw [h.alarm,untilRound,decide_eq_true_eq]
  omega

theorem shared (h : Armed x (untilRound n)) (k : Armed y always)
    (same : ∀ i : Int, 0<i → x i=y i) (t : Nat) (e : t≤20*n)
    (i : Int) (u : 0<i) : run x t i=run y t i := by
  induction t generalizing i with
  | zero => exact same i u
  | succ t ih =>
    have a : run x t 0=run y t 0 := by
      rw [(h.all t).1.atZero,(k.all t).1.atZero,pulse,pulse,untilRound,always,
        decide_eq_true (by omega : t/20<n)]
    have b : run x t (i-1)=run y t (i-1) := by
      by_cases i1 : i=1
      · rw [i1];exact a
      exact ih (by omega) _ (by omega)
    rw [run,run,Rule30.step,Rule30.step,b,ih (by omega) i u,ih (by omega) _ (by omega)]

theorem cutoff (h : Armed x (untilRound n)) (k : Armed y always)
    (same : ∀ i : Int, 0<i → x i=y i) :
    detector.eventually x ↔ ∃ j<n, sample y j=true := by
  rw [h.eventual]
  apply exists_congr
  intro j
  rw [untilRound,decide_eq_true_eq]
  apply and_congr_right
  intro l
  rw [sample,sample,shared h k same _ (by omega) _ (by decide)]

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Rearm
