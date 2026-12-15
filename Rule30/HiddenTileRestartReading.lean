import Rule30.HiddenTileRestartCode

/-!
An exact first-hit recurrence for the restart machine. Each tied
record adds the full comparison and handoff duration. The first
mismatch reports at its early or late time.
-/
namespace Rule30.HiddenTile.Restart
open Difference (firstAt detector stop)

def report (k : Nat) (w : Bits) (m : Nat) (next : Nat → Prop) (t : Nat) :=
  (w.count true<k ∧ t=Balance.arrival w) ∨
  (k<w.count true ∧ t=stop k w.length+16) ∨
  (w.count true=k ∧ ∃ u, t=stop k w.length+gap m+u ∧ next u)

def timeOf : List Job → Nat → Prop
  | [], _ => False
  | a::rs, t => report a.threshold a.word (width rs) (timeOf rs) t

variable {x y : Row} {k m t : Nat} {w : Bits}

theorem onset {u : Nat} (a : detector.fires (run x u))
    (b : ∀ r, r<u → ¬detector.fires (run x r)) :
    firstAt x t ↔ t=u := by
  constructor
  · rintro ⟨g,l⟩
    exact Nat.le_antisymm (l _ a) (Nat.le_of_not_gt fun f => b _ f g)
  rintro rfl
  exact ⟨a,fun _ g => Nat.le_of_not_gt fun f => b _ f g⟩

theorem resumeTime {d : Nat} (h : ∀ r, r<d → ¬detector.fires (run x r)) :
    firstAt x t ↔ ∃ u, t=d+u ∧ firstAt (run x d) u := by
  constructor
  · rintro ⟨a,b⟩
    have l : d≤t := Nat.le_of_not_gt fun g => h t g a
    refine ⟨t-d,by omega,?_,?_⟩
    · rwa [←run_add,Nat.add_sub_of_le l]
    intro q g
    rw [←run_add] at g
    have := b _ g
    omega
  rintro ⟨u,rfl,g,f⟩
  refine ⟨by rwa [run_add],?_⟩
  intro q a
  have l : d≤q := Nat.le_of_not_gt fun z => h q z a
  have z := f (q-d) (by rwa [←run_add,Nat.add_sub_of_le l])
  omega

theorem Ready.reading (e : Ready x k w m y) (g : Safe y m) (z : Nat → Prop)
    (a : ∀ r, Matches r y m → ∀ u, firstAt r u ↔ z u) (t : Nat) :
    firstAt x t ↔ report k w m z t := by
  by_cases h : w.count true<k
  · rw [onset (Difference.earlyHit e.high h) (fun _ q => Difference.beforeEarly e.high h q)]
    simp [report,h,Nat.not_lt_of_ge (Nat.le_of_lt h),Nat.ne_of_lt h]
  by_cases f : k<w.count true
  · have p : detector.fires (run x (stop k w.length+16)) := by
      rw [Difference.after x k w.length _ (by omega),Nat.add_sub_cancel_left]
      exact (Difference.late (e.contact (by omega)) (Difference.overshoot e.high f)).2
    have q : ∀ u, u<stop k w.length+16 → ¬detector.fires (run x u) := by
      intro u l
      by_cases b : u<stop k w.length
      · exact Difference.before e.high (by omega) b
      rw [Difference.after x k w.length u (by omega)]
      exact (Difference.late (e.contact (by omega)) (Difference.overshoot e.high f)).1 _ (by omega)
    rw [onset p q]
    simp [report,h,f,Nat.ne_of_gt f]
  have tie : w.count true=k := by omega
  rw [resumeTime (e.wait tie g)]
  simp only [report,h,f,tie,Nat.lt_irrefl,false_and,false_or,true_and,
    a _ (e.restart tie)]

theorem reading (rs : List Job) {x : Row} (s : State rs x) (t : Nat) :
    firstAt x t ↔ timeOf rs t := by
  induction rs generalizing x t with
  | nil => exact iff_of_false (fun h => blank s _ h.1) (fun h => h)
  | cons a rs ih =>
    exact (prepared s).reading (safe _) (timeOf rs) (fun _ h t => ih h t) t

theorem firstReport (limit : Bits → Nat) (word : Bits → Bits) (jobs : Bits → List Job)
    (w : Bits) (t : Nat) :
    firstAt ((prepend limit word jobs).row w) t ↔
      report (limit w) (word w) (width (jobs w)) (timeOf (jobs w)) t :=
  (ready limit word jobs w).reading (safe _) _ (fun _ h => reading _ h) t

end Rule30.HiddenTile.Restart
