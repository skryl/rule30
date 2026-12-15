import Rule30.DoubleTapePentRadixClock

/-!
Only site −535 is observed. Compare its successive periods, or use
the same four-tick test for every cycle length. Both tests are
taken on every tick, with no access to the queue or its phase.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Radix.Fifo.Clock
open Beat (trace)
set_option Elab.async false

def signal (p : Cycle) (q : Block) := trace ((encode p).row q.bits)
def changed (p : Cycle) (f : Nat → Bool) (t : Nat) := f (6566*p.size+t)≠f t

variable {p : Cycle} {q : Block} {s : State} {i j t : Nat}

theorem status (p : Cycle) (q : Block) (i : Nat) :
    CTS.halted (p.source q i) ↔ ∃ b,state p q.phase i=marker b := by
  have h := represents p q i
  rw [CTS.halted,(p.aligned q i).1]
  cases a : p.queue q i
  · rw [a] at h
    exact ⟨fun _ => h,fun _ => rfl⟩
  all_goals
    rw [a] at h
    unfold Represents at h
    simp at h
    rw [h]
    decide +kernel

theorem remains (h : CTS.halted (p.source q i)) (l : i≤j) : CTS.halted (p.source q j) := by
  obtain ⟨b,u⟩ := (status p q i).mp h
  apply (status p q j).mpr
  rw [←Nat.add_sub_of_le l]
  exact ⟨_,on_marker u _⟩

theorem sample_eq (p : Cycle) (q : Block) (i : Nat) :
    sample p q.phase i=state p q.phase (i+1) := rfl

theorem sample_opposite (h : CTS.halted (p.source q (i+1))) :
    ¬(sample p q.phase (i+p.size)=0 ↔ sample p q.phase i=0) := by
  obtain ⟨b,e⟩ := (status p q _).mp h
  rw [sample_eq,sample_eq,show i+p.size+1=i+1+p.size by omega,opposite e,e,
    marker_zero,marker_zero]
  cases b <;> decide

theorem quiet (h : ¬CTS.halted (p.source q (i+1))) : sample p q.phase i≠0 := by
  intro e
  exact h ((status p q _).mpr ⟨false,e⟩)

theorem changed_iff (p : Cycle) (q : Block) (t : Nat) :
    changed p (signal p q) t ↔ t%6566=1253 ∧
      ¬(sample p q.phase (t/6566+p.size)=0 ↔ sample p q.phase (t/6566)=0) := by
  rw [signal,built]
  exact PeriodTest.all_ticks (regular p) (repeats p) q.phase t

theorem after_halt (h : CTS.halted (p.source q i)) (l : i≤t/6566+1) :
    changed p (signal p q) t ↔ t%6566=1253 := by
  rw [changed_iff]
  exact and_iff_left (sample_opposite (remains h l))

theorem sound (h : changed p (signal p q) t) :
    CTS.halted (p.source q (t/6566+p.size+1)) := by
  apply Classical.byContradiction
  intro e
  have u : ¬CTS.halted (p.source q (t/6566+1)) := fun a => e (remains a (by omega))
  exact ((changed_iff p q t).mp h).2 (iff_of_false (quiet e) (quiet u))

/-- Every comparison is at a single site with a fixed lag.
No external choice of a sampling phase appears on the right. -/
theorem heartbeat (p : Cycle) (q : Block) :
    Halts CTS.next CTS.halted (CTS.initial p.program q.bits) ↔
      ∃ t, run ((encode p).row q.bits) (6566*p.size+t) (-535)≠
        run ((encode p).row q.bits) t (-535) := by
  change _ ↔ ∃ t,changed p (signal p q) t
  constructor
  · rintro ⟨i,h⟩
    refine ⟨6566*i+1253,?_⟩
    exact (after_halt (p:=p) (q:=q) (i:=i) (t:=6566*i+1253) h (by omega)).mpr (by omega)
  rintro ⟨t,e⟩
  exact ⟨t/6566+p.size+1,sound (p:=p) (q:=q) (t:=t) e⟩

theorem pulse (p : Cycle) (q : Block) (t : Nat) :
    PeriodTest.Pulse.complete (signal p q) t ↔
      ∃ i,t=6566*i+6034 ∧ sample p q.phase i=0 := by
  rw [signal,built]
  exact (PeriodTest.Pulse.view (regular p) q.phase).complete t

/-- The same four positions in the temporal column work for all
cycle lengths. Once the queue empties, at least one of each pair
of samples a cycle apart triggers. -/
theorem uniform (p : Cycle) (q : Block) :
    Halts CTS.next CTS.halted (CTS.initial p.program q.bits) ↔
      ∃ t,PeriodTest.Pulse.complete (signal p q) t := by
  constructor
  · rintro ⟨i,h⟩
    have k := sample_opposite (p:=p) (q:=q) (i:=i) (remains (i:=i) h (by omega))
    by_cases a : sample p q.phase i=0
    · exact ⟨_,(pulse _ _ _).mpr ⟨i,rfl,a⟩⟩
    have b : sample p q.phase (i+p.size)=0 := by
      apply Classical.byContradiction
      intro e
      exact k (iff_of_false e a)
    exact ⟨_,(pulse _ _ _).mpr ⟨_,rfl,b⟩⟩
  rintro ⟨t,f⟩
  obtain ⟨i,_,a⟩ := (pulse _ _ _).mp f
  exact ⟨i+1,(status p q _).mpr ⟨false,a⟩⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Radix.Fifo.Clock
