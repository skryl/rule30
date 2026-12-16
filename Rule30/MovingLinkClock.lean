import Rule30.MovingLinkChoice
import Rule30.WatchHeadCanalRepetitionClock

/-! The old receiver only compares one fixed cell with its own
value thirteen ticks earlier. It needs no signal from the moving
marker to choose when to look. -/
namespace Rule30.MovingLink
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Repetition (Failed Broken)

variable {x : Row} {d : Int} {t p k : Nat}

theorem station (h : Lower x d p) (n : Nat) :
    Lower x (d-41*↑n) (p+n) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [show d-41*↑(n+1:Nat)=d-41*↑n-41 by omega,←Nat.add_assoc]
    exact ih.west

theorem ticking (h : Lower x d p) (a : ∀ i<t, ¬hit (run x i) d) :
    run x t d = clock (p+t) := by
  suffices g : Lower (run x t) d (p+t) from g.current
  induction t with
  | zero => exact h
  | succ t ih =>
    rw [←Nat.add_assoc]
    exact (ih (fun i u => a i (by omega))).next (a t (by omega))

theorem missed (h : Lower x d p) (a : First x d k) (q : Pulse (run x k) d)
    (l : 12≤k) (v : (p+k)%13=11) : Broken (run x) d (k+1) := by
  have r (t : Nat) (u : t≤k) : run x t d = clock (p+t) :=
    ticking h (fun i g => a.2 _ (by omega))
  refine ⟨by omega,?_,?_,?_⟩
  · rw [r _ (by omega),clock,show (p+(k+1-13))%13=12 by omega]
    decide
  · have e := q.1 1
    rw [Int.natCast_one] at e
    rw [run,step,e,q.now.1,q.now.2]
    decide
  intro t u
  rw [r _ (by omega),r _ (by omega),clock,clock,show (p+(t+13))%13=(p+t)%13 by omega]

namespace Relay
variable {a b : Bool}

theorem times (h : Loaded x d 239 (word a b)) (n : Nat) :
    if a || b then Broken (run x) (d-41*↑n) ((if a then 113 else 295)+129*n)
    else ¬Failed (run x) (d-41*↑n) := by
  have g := priority h n
  split <;> rename_i e
  · rw [if_pos e] at g
    cases a <;> simp only [Bool.false_eq_true,↓reduceIte] at g ⊢
    · rw [show 295+129*n=294+129*n+1 by omega]
      exact missed (station h.1 n) g.1 g.2 (by omega) (by omega)
    rw [show 113+129*n=112+129*n+1 by omega]
    exact missed (station h.1 n) g.1 g.2 (by omega) (by omega)
  rw [if_neg e] at g
  rintro ⟨t,m⟩
  apply m
  have r (k : Nat) : run x k (d-41*↑n) = clock (3+n+k) :=
    ticking (station h.1 n) (fun i _ => g n i)
  rw [r,r,clock,clock,show (3+n+(t+13))%13=(3+n+t)%13 by omega]

theorem receiver (n : Nat) (a b : Bool) :
    Failed (run (lay (41*↑n) 3 (word a b))) 0 ↔ (a || b)=true := by
  have g := times (board (41*↑n) a b) n
  rw [Int.sub_self] at g
  split at g <;> rename_i e
  · exact ⟨fun _ => e,fun _ => g.fails⟩
  exact ⟨fun f => (g f).elim,fun f => (e f).elim⟩

end Relay
end Rule30.MovingLink
