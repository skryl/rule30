import Rule30.ClockAlarmRoute

/-!
A protected alternating half-line supplies the last seven cells of
the marker. A one closes it permanently. A zero exposes the marker
at exactly the scheduled tick. Only the word at the fixed station
is inspected, with no timing condition on the detector.
-/
namespace Rule30.ClockAlarm
open Ruler (frame)
open Quad.Glider.Courier (Below paste rewind rewind_high rewind_low)
open ClockSelector.Background (sky)
open ClockSelector (checker odd)

def wall (x : Row) (j : Int) (t : Nat) :=
  paste x (rewind (sky 0) (checker j 1) j t) j

variable {x : Row} {j : Int} {t n : Nat} {b : Bool}

theorem wall_high (x : Row) (j : Int) (n : Nat) :
    ∀ i≥j, wall x j n i=x i := by
  intro i hi
  rw [wall,paste,if_neg (by omega)]

theorem wall_low (h : Before x j n) :
    Below (frame (wall x j n) n) (checker j 1) j := by
  let w := rewind (sky 0) (checker j 1) j n
  have f (u : Nat) (hu : u≤n) : Below (frame (wall x j n) u) (frame w u) j := by
    induction u with
    | zero =>
      rw [Ruler.origin,Ruler.origin]
      intro i hi
      rw [wall,paste,if_pos hi]
    | succ u ih =>
      rw [Ruler.add,Ruler.add]
      apply next_low (ih (by omega))
      have a := Ruler.same (wall_high x j n) u
      have c := Ruler.same (rewind_high (sky 0) (checker j 1) j n) u
      change ∀ i≥j, frame w u i=frame (sky 0) u i at c
      rw [time_shift,Nat.zero_add] at c
      rw [Port,Port,a _ (by omega),a _ (by omega),c _ (by omega),c _ (by omega)]
      exact (h u (by omega)).1
  intro i hi
  exact (f _ (Nat.le_refl n) i hi).trans (rewind_low _ _ _ _ i hi)

theorem no_early (h : Before x j n) (lt : t<n) :
    ¬Hit (run (wall x j n) t) (j+n) := by
  intro hit
  apply (h t lt).2 _ (Ruler.same (wall_high x j n) t)
  intro k hk
  rw [frame,show j+↑(n-t)-↑k+↑t=j+↑n-↑k by omega]
  exact hit k hk

def Rim (x : Row) (j : Int) := ∀ k : Nat, x (j-↑k) = decide (k%2=0)

theorem Rim.next (h : Rim x j) : Rim (step x) j := by
  intro k
  have top : (x (j-↑k) || x (j-↑k+1)) = true := by
    cases k with
    | zero => rw [h]; rfl
    | succ k =>
      rw [h,show j-↑(k+1:Nat)+1=j-↑k by omega,h]
      simp only [Bool.or_eq_true,decide_eq_true_eq]
      omega
  rw [step,localRule,top,Bool.xor_true,show j-↑k-1=j-↑(k+1:Nat) by omega,h]
  apply Bool.eq_iff_iff.mpr
  simp
  omega

theorem Rim.later (h : Rim x j) (u : Nat) : ¬Hit (run x u) j := by
  have g : Rim (run x u) j := by
    induction u with
    | zero => exact h
    | succ u ih => exact ih.next
  intro e
  have a := e 0 (by decide)
  rw [g] at a
  contradiction

theorem edge (h : Before x j n) {k : Nat} (hk : 0<k) :
    run (wall x j n) n (j+↑n-↑k)=decide (k%2=0) := by
  have e := wall_low h (j-↑k) (by omega)
  rw [frame,show j-↑k+↑n=j+↑n-↑k by omega,checker,odd] at e
  rw [e]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

theorem arrives (a : frame x n j=b) :
    run (wall x j n) n (j+↑n) = b :=
  (Ruler.same (wall_high x j n) n j (by omega)).trans a

theorem signal (h : Before x j n) (a : frame x n j=false) :
    Hit (run (wall x j n) n) (j+↑n) := by
  intro k hk
  by_cases z : k=0
  · subst k
    rw [Int.natCast_zero,Int.sub_zero,arrives a]
    rfl
  rw [edge h (by omega),mark]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

theorem quiet (h : Before x j n) (a : frame x n j=true) (u : Nat) :
    ¬Hit (run (wall x j n) u) (j+↑n) := by
  by_cases lt : u<n
  · exact no_early h lt
  have g : Rim (run (wall x j n) n) (j+↑n) := by
    intro k
    by_cases z : k=0
    · subst k
      rw [Int.natCast_zero,Int.sub_zero,arrives a]
      rfl
    exact edge h (by omega)
  rw [show u=n+(u-n) by omega,run_add]
  exact g.later _

end Rule30.ClockAlarm
