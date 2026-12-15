import Rule30.DoubleLiveRouteDrainTaps
import Rule30.TwoMachine

/-!
A reusable two-input layout for a conditional extra decrement.
A unit of X occupies four slots, a unit of Y two. If X is empty
the two-slot path still restores the same X representation.
The X pulse sits at a single physical site between the first Y test
and the decision to perform the extra decrement.
-/
namespace Rule30.Two.Drain
open Double.Live
open Double.Live.Route (raw first write write_eq)

/-- X is ordinary unary with a leading blank and one unit every four slots. -/
def xs (i : Nat) : Train := fun k => decide (k%4=1 ∧ k/4<i)

/-- Each Y bead occurs twice, including the sentinel. -/
def ys (j : Nat) : Train := fun k => unary j (k/2)

def job (i j w : Nat) : Job where
  b := xs i
  c := ys j
  bound := 4*i+2*j+2
  word := w ||| 1
  stopB k l := decide_eq_false (by omega)
  stopC k l := decide_eq_false (by omega)

def Ready (i j : Nat) (z : Row) := Fits z (xs i) (ys j) ∧ z 1=true

variable {z w : Row} {i j : Nat}

/-- Every hit, including when one or both counters start at zero. -/
theorem Ready.fires (h : Ready i j z) (t : Nat) :
    (detector false).fires (run z t) ↔ t=128*j+123 ∧ j%2=0 ∧ j<2*i := by
  rw [Fits.event h.1]
  simp only [xs,ys,unary,decide_eq_true_eq,decide_eq_false_iff_not]
  constructor
  · rintro ⟨n,_,⟨_,_⟩,_,_,_⟩
    omega
  rintro ⟨_,_,_⟩
  exact ⟨2*j+1,by omega,⟨by omega,by omega⟩,by omega,by omega,by omega⟩

theorem Ready.quiet (h : Ready i j z) (t : Nat) (l : t<128*j+123) :
    ¬(detector false).fires (run z t) := by rw [h.fires];omega

/-- The next Y test is the complement of one physical site. -/
def yMore (z : Row) := !z (-187)

theorem Ready.yMore (h : Ready i j z) : Drain.yMore z=decide (0<j) := by
  rw [Drain.yMore,(taps h.1 (by simp [xs]) (by simp [xs]) (by simp [ys,unary])
    (by simp [ys,unary])).1,Bool.not_not]
  rfl

theorem Ready.later (h : Ready i j z) : run z 122 (-65)=decide (0<j) :=
  (taps h.1 (by simp [xs]) (by simp [xs]) (by simp [ys,unary]) (by simp [ys,unary])).2

theorem Ready.xMore (h : Ready i j z) : run z 122 1=decide (0<i) :=
  (first h.1 1).trans (by simp [xs])

theorem Ready.selected (h : Ready i j z) : run z 128 1=(!decide (0<i)) :=
  (carry h.1 1 (by simp [ys,unary])).trans (by simp [xs])

private theorem dropY (n j : Nat) : drop (ys (j+n)) (2*n)=ys j := by
  funext k
  simp only [drop,ys,unary,show (2*n+k)/2≤j+n ↔ k/2≤j by omega]

theorem Ready.middle (h : Ready (i+1) (j+1) z) :
    Fits (run z 128) (drop (xs (i+1)) 2) (ys j) := by
  have f := Fits.after h.1 2
  rw [dropY 1 j] at f
  exact f

theorem Ready.extra (h : Ready (i+1) (j+1) z) :
    Drain.yMore (run z 128)=decide (0<j) := by
  rw [Drain.yMore,(taps h.middle (by simp [drop,xs]) (by simp [drop,xs])
    (by simp [ys,unary]) (by simp [ys,unary])).1,Bool.not_not]
  rfl

/-- With X empty, each subsequent loop spends exactly one Y unit. -/
theorem single (h : Ready 0 (j+1) z) : Ready 0 j (run z 128) := by
  have e : drop (xs 0) 2=xs 0 := by funext k;simp [xs,drop]
  have f := Fits.after h.1 2
  rw [e,dropY 1 j] at f
  exact ⟨f,h.selected⟩

/-- With X positive, the extra decrement takes a further 128 ticks.
Both branches re-enter the very same relation, including their tails. -/
theorem double (h : Ready (i+1) (j+2) z) : Ready i j (run z 256) := by
  have e : drop (xs (i+1)) 4=xs i := by
    funext k
    simp only [xs,drop,show (4+k)%4=k%4 by omega,show (4+k)/4=k/4+1 by omega,
      Nat.add_lt_add_iff_right]
  have f := Fits.after h.1 4
  rw [e,dropY 2 j] at f
  have a := carry h.1 3 (by simp [ys,unary])
  rw [show xs (i+1) 3=false by simp [xs]] at a
  exact ⟨f,a⟩

theorem repeated (n : Nat) (h : Ready 0 (j+n) z) :
    Ready 0 j (run z (128*n)) := by
  induction n generalizing z with
  | zero => exact h
  | succ n ih =>
    rw [Nat.mul_succ,Nat.add_comm,run_add]
    exact ih (single h)

theorem pairs (n : Nat) (h : Ready (i+n) (j+2*n) z) :
    Ready i j (run z (256*n)) := by
  induction n generalizing z with
  | zero => exact h
  | succ n ih =>
    rw [Nat.mul_succ,Nat.add_comm,run_add]
    rw [Nat.mul_succ,← Nat.add_assoc] at h
    exact ih (double h)

/-- A single write physically replaces the current X test, with every
other cell already in the right state for the alternative run. -/
theorem change (h : Ready i j z) (l : i≤1) (v : Bool) :
    ∃ w, Ready v.toNat j w ∧ (∀ k>0, z k=w k) ∧ write (run z 122) v=run w 122 := by
  let w : Row := fun k => if k≤0 then seed (xs v.toNat) (ys j) 0 k else z k
  have f : Fits w (xs v.toNat) (ys j) := by
    intro k
    rw [show w (-↑k)=seed (xs v.toNat) (ys j) 0 (-↑k) by simp [w]]
    exact fits_seed _ _ _ k
  have r : ∀ k>0, z k=w k := by intro k a;simp [w,(show ¬ k≤0 by omega)]
  have a (k : Nat) (g : k≠1) : xs i k=xs v.toNat k := by
    have e : v.toNat≤1 := by cases v <;> decide
    rw [xs,xs,decide_eq_false (by omega),decide_eq_false (by omega)]
  have e := write_eq h.1 f r a
  rw [show xs v.toNat 1=v by cases v <;> rfl] at e
  exact ⟨w,⟨f,(r 1 (by decide)).symm.trans h.2⟩,r,e⟩

/-- Both controlled paths can execute another k loops. With j=k the
next Y tests are opposite, after arbitrarily many completed commands. -/
theorem steer (h : Ready i (j+2) z) (l : i≤1) (v : Bool) (k : Nat) (a : k≤j) :
    Ready 0 ((if v then j else j+1)-k)
      (run (write (run z 122) v) ((if v then 134 else 6)+128*k)) := by
  obtain ⟨w,f,_,r⟩ := change h l v
  rw [r,run_add,← run_add w 122]
  apply repeated
  rw [Nat.sub_add_cancel (by split <;> omega)]
  cases v
  · exact single f
  exact double f

theorem changed_test (h : Ready i (j+2) z) (l : i≤1) (v : Bool) :
    yMore (run (write (run z 122) v) ((if v then 134 else 6)+128*j))=(!v) := by
  rw [(steer h l v j (Nat.le_refl _)).yMore]
  cases v <;> simp <;> omega

end Rule30.Two.Drain
