import Rule30.DoubleRelayWireHead

/-!
The X and Y loops both have physical positive and zero exits.
Every nonfinal step takes thirteen ticks. On a miss the last
bypass consumes the unused padding and enters the silent loop.
-/
namespace Rule30.Two.Feedback.Five.Watch.Wire
open Window (alarm)

variable {m a n p : Nat} {ds : Tape} {q : Bool} {x : Row}

theorem At.toggle (h : At m x (2::ds) q) : At m (run x 13) ds (!q) := by
  have r := h.next
  rw [invert] at r;exact r

theorem At.copy (h : At m x (0::ds) q) : At m (run x 13) ds q := by
  have r := h.next
  rw [Wire.copy] at r;exact r

theorem At.drain (h : At m x (bank a (n+1) p) q) :
    At m (run x 13) (bank a n p) (!q) := by
  rw [front] at h;exact h.toggle

theorem At.enter (h : At m x (bank a 0 p) q) :
    At m (run x 13) (tail a p) q := by
  rw [head] at h;exact h.copy

theorem At.proceed (h : At m x (tail (a+1) p) q) :
    At m (run x 13) (bank a 1 p) q := by
  rw [Wire.next] at h;exact h.copy

theorem At.wait (h : At m x ds q) (j : Nat) (u : j<13*ds.length) :
    ¬ alarm.fires (run x j) := h.report.quiet _ (by unfold time;omega)

theorem At.done (h : At m x ds q) :
    East (run x (13*ds.length)) (right m 0) := by
  have e := h.east.run (13*ds.length)
  rw [show right m ds.length+↑(13*ds.length:Nat)=right m 0 by
    have := h.le;unfold right;omega] at e
  exact e

inductive Live (m : Nat) : Config Label → Row → Prop
  | scan {a n p q x} (h : At m x (bank a n p) q) : Live m (live a q n) x
  | change {a p q x} (h : At m x (tail a p) q) : Live m (written a q) x
  | silent {x j} (h : East x j) (l : right m 0≤j)
      (off : ¬alarm.eventually x) : Live m rest x

variable {s : Config Label}

theorem Live.finish (r : Live m s x) (g : stopped table s) :
    alarm.eventually x := by
  cases r with
  | scan h => exact False.elim (active _ _ _ g)
  | @change a p q x h =>
    obtain ⟨rfl,rfl⟩ := (accept a q).mp g
    exact h.report.ever.mpr (by rw [runTail];rfl)
  | silent _ _ _ => simp [rest,stopped,table] at g

theorem Live.advance (r : Live m s x) (g : ¬stopped table s) :
    ∃ k : Nat, 0<k ∧ Live m (step table s) (run x k) ∧
      ∀ j, j<k → ¬alarm.fires (run x j) := by
  cases r with
  | @scan a n p q x h =>
    refine ⟨13,by omega,?_,fun j l => h.wait _ (by rw [bankLength];omega)⟩
    cases n with
    | zero => rw [enter];exact .change h.enter
    | succ n => rw [drain];exact .scan h.drain
  | @change a p q x h =>
    cases a with
    | zero =>
      have e : q=false := by cases q <;> simp_all [accept]
      subst q
      have quiet : ¬alarm.eventually x := by rw [h.report.ever,runTail];decide
      refine ⟨13*(tail 0 p).length,by rw [tailLength];omega,?_,h.wait⟩
      rw [retire]
      apply Live.silent h.done (Int.le_refl _)
      rintro ⟨t,w⟩
      exact quiet ⟨13*(tail 0 p).length+t,by rw [run_add];exact w⟩
    | succ a =>
      rw [proceed]
      exact ⟨13,by omega,.scan h.proceed,fun j hj => h.wait j (by rw [tailLength];omega)⟩
  | @silent x j e l u =>
    refine ⟨1,by omega,?_,fun i _ a => u ⟨i,a⟩⟩
    rw [idle]
    apply Live.silent (e.run 1) (by omega)
    rintro ⟨t,w⟩
    exact u ⟨1+t,by rw [run_add];exact w⟩

def sim : Realizes table alarm where
  Rel s x := ∃ m, Live m s x
  finish := by rintro z x ⟨m,v⟩ e;exact v.finish e
  advance := by
    rintro z x ⟨m,v⟩ e
    obtain ⟨k,p,t,u⟩ := v.advance e
    exact ⟨k,p,⟨m,t⟩,u⟩

theorem init {y : Nat} (h : At m x (bank a (count y) p) (low y)) :
    sim.Rel (begin a y) x := by
  rw [←start]
  exact ⟨m,.scan h⟩

theorem verdict {y : Nat} (h : At m x (bank a (count y) p) (low y)) :
    (Halts (step table) (stopped table) (begin a y) ↔ alarm.eventually x) ∧
    (alarm.eventually x ↔ (a+y)%2=0) := by
  refine ⟨sim.correct (init h),?_⟩
  rw [h.report.ever,runBank,result,decide_eq_true_eq]

end Rule30.Two.Feedback.Five.Watch.Wire
