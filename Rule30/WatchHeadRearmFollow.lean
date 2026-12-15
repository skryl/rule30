import Rule30.WatchHeadRearmInstall

/-! An exact packed calculation above the lower wall. A new eastern
suffix above site thirteen can be tested at any phase without altering
the invariant. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Rearm
open Watched.Control (build edge one right)

variable {s : Modes} {x y : Row} {t z : Nat}

theorem Ready.change (h : Ready x s t) (same : ∀ i≤(13:Int), y i=x i) :
    Ready y s t := by
  obtain ⟨a,w,b,c⟩ := h
  refine ⟨fun i => (same _ (by omega)).trans (a i),w,b,?_⟩
  intro i hi
  rw [same _ (by omega)]
  exact c i hi

theorem Ready.step (h : Ready (build (west s t) z) s t) :
    Rule30.step (build (west s t) z)=
      build (west s (t+1)) (Watched.tick (pulse s t) z) := by
  obtain ⟨_,w,b,c⟩ := h
  rw [rail]
  apply one
  intro d
  rw [←edge (west s t),show (1:Int)=1+↑(0:Nat) by decide,←c _ (by decide)]
  exact (closed (s (t/20)) ⟨t%20,by omega⟩ _ b).1 d

def walk (s : Modes) (t z : Nat) : Nat → Nat
  | 0 => z
  | k+1 => Watched.tick (pulse s (t+k)) (walk s t z k)

theorem Ready.after (h : Ready (build (west s t) z) s t) (k : Nat) :
    Ready (run (build (west s t) z) k) s (t+k) ∧
    run (build (west s t) z) k=build (west s (t+k)) (walk s t z k) := by
  induction k with
  | zero => exact ⟨h,rfl⟩
  | succ k ih =>
    rw [run,walk,←Nat.add_assoc]
    refine ⟨ih.1.next.1,?_⟩
    rw [ih.2]
    exact (ih.2 ▸ ih.1 : Ready (build (west s (t+k)) (walk s t z k)) s (t+k)).step

theorem Ready.bit (h : Ready (build (west s t) z) s t) (k : Nat) :
    run (build (west s t) z) k 9=(walk s t z k).testBit 8 := by
  rw [(h.after k).2]
  exact right _ _ 8

def quiet (s : Modes) (t z : Nat) : Nat → Bool
  | 0 => true
  | k+1 => (!(s (t/20) && t%20==16 && z.testBit 8)) &&
    quiet s (t+1) (Watched.tick (pulse s t) z) k

theorem scanned {k : Nat} (h : Ready (build (west s t) z) s t) (q : quiet s t z k=true) :
    ∀ u<k, ¬detector.fires (run (build (west s t) z) u) := by
  induction k generalizing t z with
  | zero => intro u a;omega
  | succ k ih =>
    rw [quiet,Bool.and_eq_true] at q
    intro u a
    cases u with
    | zero =>
      rw [run,h.alarm,show build (west s t) z 9=z.testBit 8 from right _ _ 8]
      rintro ⟨r,p,b⟩
      simp [r,p,b] at q
    | succ u =>
      rw [show u+1=1+u by omega,run_add,show run (build (west s t) z) 1=
            build (west s (t+1)) (Watched.tick (pulse s t) z) from h.step]
      have e := h.next.1
      rw [h.step] at e
      exact ih e q.2 u (by omega)

theorem disabled {n k : Nat} (h : Ready (build (west (untilRound n) t) z) (untilRound n) t)
    (q : quiet (untilRound n) t z k=true) (endTime : 20*n≤t+k) :
    ¬detector.eventually (build (west (untilRound n) t) z) := by
  rintro ⟨u,p⟩
  by_cases l : u<k
  · exact scanned h q _ l p
  rw [(h.after u).1.alarm,untilRound,decide_eq_true_eq] at p
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Rearm
