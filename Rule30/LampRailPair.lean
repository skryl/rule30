import Rule30.LampRailDecision
import Rule30.LampLoopRun

/-!
Each ready orbit repeatedly uses the same XOR construction in two
successive passes with different results. The earlier instruction
returns a high register. The later instruction returns a low register.
Both start with a change from one to zero at the first input.
-/
namespace Rule30.Quick.LampRail
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 11000

variable {u v : Row} {x : Nat}

theorem allHits (h : Ready x) (t : Nat) (l : 7<t) :
    alarm.fires (run (row x) t) ↔ ∃ i, t=8*i+15 ∧ Decision (run (row x) (8*i)) := by
  constructor
  · intro e
    obtain ⟨j,rfl,p⟩ := (h.reports _).mp e
    obtain ⟨i,rfl⟩ : ∃ i, j=i+1 := ⟨j-1,by omega⟩
    refine ⟨i,by omega,?_⟩
    rw [h.round]
    exact decision (h.stable _) p
  rintro ⟨i,rfl,p⟩
  rw [run_add]
  exact p.1.fires.mpr p.2

theorem window (h : Ready x) (n : Nat) :
    ∃ t, n≤t ∧ t<n+1208 ∧ Decision (run (row x) t) ∧ alarm.fires (run (row x) (t+15)) := by
  obtain ⟨j,l,r,d⟩ := LampNand.recurring false h ((n+7)/8+1)
  change j≤(n+7)/8+1+150 at r
  obtain ⟨i,rfl⟩ : ∃ i, j=i+1 := ⟨j-1,by omega⟩
  have p : Decision (run (row x) (8*i)) := by
    rw [h.round]
    exact decision (h.stable _) ((LampNand.zero_iff _).mp d)
  exact ⟨_,by omega,by omega,p,by rw [run_add];exact p.1.fires.mpr p.2⟩

structure Pair (u : Row) : Prop where
  first : Meeting u
  second : Decision (run u 8)
  high : report u=false
  previous : u 1=true
  next : run u 8 1=true

theorem pairs (h : Ready x) (n : Nat) :
    ∃ j, n≤j ∧ j≤n+175 ∧ Pair (run (row x) (8*j)) := by
  obtain ⟨j,l,r,a,p,b,d⟩ := LampLoop.triple h n
  have m : mark (word x (j+2))=true := (LampNand.zero_iff _).mp d
  have q : mark (word x (j+1))=false := by
    have t := ((Bool.and_eq_true _ _).mp m).1
    rw [word,b.1.update] at t
    change (!mark (word x (j+1)))=true at t
    rwa [Bool.not_eq_true'] at t
  have k := meeting a.1 (show required (word x j)=true by rw [required,a.2,p];rfl)
  refine ⟨j,l,r,?_⟩
  rw [h.round]
  refine ⟨k,?_,?_,a.2,?_⟩
  · rw [a.1.pass]
    exact decision b.1 m
  · apply Bool.eq_false_iff.mpr
    intro v
    have s : mark (word x (j+1))=true := ((a.1.readout 15).mp (k.fires.mpr v)).2
    rw [s] at q
    contradiction
  rw [a.1.pass]
  exact b.2

/-- Changes to the wall phase, the eastern input, or the four
selector cells distinguish the two physical openings. -/
def controls : List Int := [-6,-5,-4,5,6,7,8,9]

private theorem sameDate (a : Meeting u) (b : Meeting v)
    (e : ∀ i∈controls, source u i=source v i) : date u=date v := by
  have s := a.start.visible.2.1
  have t := b.start.visible.2.1
  have p := a.start.visible.1
  have q := b.start.visible.1
  have r : LampMiss.stamp (state (date u) 0) (date v) := by
    change wall (date u) 4=wall (date v) 4 ∧ wall (date u) 5=wall (date v) 5 ∧
      wall (date u) 6=wall (date v) 6
    rw [←s.1,←s.2.1,←s.2.2,e (-4) (by decide),e (-5) (by decide),e (-6) (by decide)]
    exact t
  unfold phase at p q
  exact (LampMiss.phase (by unfold LampMiss.slot;omega) (by omega) _).mp r

theorem Pair.different (a : Pair u) :
    ∃ i∈controls, source u i≠source (run u 8) i := by
  apply Classical.byContradiction
  intro h
  have e (i : Int) (l : i∈controls) : source u i=source (run u 8) i :=
    Classical.byContradiction (fun r => h ⟨i,l,r⟩)
  have v := a.high
  have k : report u=report (run u 8) := by
    unfold report request armed
    rw [a.first.after,a.second.1.after,a.previous,a.next,sameDate a.first a.second.1 e,
      e 5 (by decide),e 6 (by decide),e 7 (by decide),e 8 (by decide),e 9 (by decide)]
  rw [k,a.second.2] at v
  contradiction

theorem Pair.timing (a : Pair u) :
    source u 1=false ∧ source (run u 8) 1=false ∧
    run u 16 1=true ∧ run u 24 1=false ∧
    Pace.clocked.fires (run u 17) ∧ ¬Pace.clocked.fires (run u 25) ∧
    Pace.clocked.fires (run u 33) := by
  have r := a.first.real
  have s := a.second.1.real
  have k : report u≠true := by rw [a.high];decide
  have v := (not_congr r.register.2).mpr k
  have w := s.register.2.mpr a.second.2
  have b := r.early.mpr k
  have c := (not_congr s.early).mpr (not_not_intro a.second.2)
  have d := s.delay a.second.2
  simp only [←run_add] at v w b c d
  exact ⟨by rw [a.first.after,a.previous];rfl,by rw [a.second.1.after,a.next];rfl,
    (show ∀ b : Bool, b≠false → b=true by decide) _ v,w,b,c,d⟩

end Rule30.Quick.LampRail
