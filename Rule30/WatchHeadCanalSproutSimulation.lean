import Rule30.WatchHeadCanalSproutRun
import Rule30.WatchHeadCanalSproutLive
import Rule30.WatchHeadCanalSproutWild
import Rule30.WatchHeadCanalSproutDone

/-! All six configurations share one command simulation, raw
clock geometry and fixed detector. Every unmarked advance on
a nonempty tape lasts exactly the physical raw movement time. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Sprout

def related (n : Nat) (s : CTS.Config prog) (x : Row) :=
  ∃ a b c k, Valid b c ∧ s=current a b c k ∧ x=run (place n a b c) (time a b c k) ∧
    ∀ i<k, ¬goal.marked (current a b c i)

variable (n : Nat)

theorem report (a : Bool) : Watched.Control.First (place n a true false) (stamp n a) := by
  cases a
  · exact late n
  exact early n

theorem silent (a c : Bool) : ¬Watched.alarm.eventually (place n a false c) := by
  cases a <;> cases c
  · exact doneLate n
  · exact wildLate n
  · exact doneEarly n
  exact wildEarly n

theorem slack (a : Bool) : trigger a<stamp n a := by
  cases a <;> simp [stamp,trigger,hit,born,first] <;> omega

private theorem finish {s : CTS.Config prog} {x : Row}
    (h : related n s x) (g : goal.marked s) : Watched.alarm.eventually x := by
  obtain ⟨a,b,c,k,v,rfl,rfl,_⟩ := h
  obtain ⟨rfl,rfl⟩ := (event a b c v k).mp g
  have q : c=false := v.resolve_left (by decide)
  subst c
  rw [(activeTimes a).2.2.2]
  refine ⟨stamp n a-trigger a,?_⟩
  rw [←run_add,Nat.add_sub_of_le (Nat.le_of_lt (slack n a))]
  exact (report n a).1

private theorem progress {s : CTS.Config prog} {x : Row} (h : related n s x)
    (g : ¬goal.marked s) :
    ∃ d : Nat, 0<d ∧ related n (CTS.next s) (run x d) ∧
      (∀ u<d, ¬Watched.alarm.fires (run x u)) := by
  obtain ⟨a,b,c,k,v,rfl,rfl,p⟩ := h
  have r (i : Nat) (l : i<k+1) : ¬goal.marked (current a b c i) := by
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with j|j
    · exact p i j
    exact j.symm ▸ g
  refine ⟨2*duration a b c k,by have := positiveDuration a b c k;omega,?_,?_⟩
  · exact ⟨a,b,c,k+1,v,(advance a b c k).symm,by rw [←run_add,nextTime],r⟩
  intro u l t
  rw [←run_add] at t
  cases b
  · exact silent n a c ⟨_,t⟩
  have q : c=false := v.resolve_left (by decide)
  subst c
  have e : k+1≤3 := Nat.le_of_not_gt (fun f => r 3 f (generation a).2.2.2.1)
  have w : time a true false (k+1)≤trigger a := by
    rw [←(activeTimes a).2.2.2]
    rcases Nat.lt_or_eq_of_le e with f|f
    · exact Nat.le_of_lt (increasing _ _ _ f)
    rw [f];exact Nat.le_refl _
  rw [nextTime] at w
  have := slack n a
  exact (report n a).2 _ (by omega) t

def simulation : Simulation (@CTS.next prog) goal.marked Watched.alarm where
  Rel := related n
  finish := finish n
  advance := progress n

theorem init (a b c : Bool) (v : Valid b c) :
    (simulation n).Rel (source a b c) ((encode n).row [a,b,c]) :=
  ⟨a,b,c,0,v,rfl,installed n a b c,by intro i h;omega⟩

theorem result (a b c : Bool) (v : Valid b c) :
    marked a b c ↔ Watched.alarm.eventually ((encode n).row [a,b,c]) :=
  (simulation n).correct (init n a b c v)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Sprout
