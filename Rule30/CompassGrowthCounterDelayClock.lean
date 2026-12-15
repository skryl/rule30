import Rule30.CompassGrowthCounterDelayInput

/-!
Both physical inputs use the same stored-table walker and alarm.
Up to and including the selected visit they produce the same
reports at identical dates. One walker then returns to the physical
origin while the other is still away.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Delay
open Clock (Crop Stream)
open Clock.Walker (fire Mark)

variable {k : Nat} (p : Program k) (c : State k) (n : Nat) (b : Bool)
  {s : Nat → Crop}

def tick (i : Nat) := elapsed (row p c n b) i+1

theorem stream (e : k%2=0) :
    Stream (Clock.sample (row p c n b)) (code.row (input p c n b)) := by
  rw [prepare p c n b e]
  exact Clock.stream (support p c n e b)

theorem clean (e : k%2=0) (a : Stream s (code.row (input p c n b))) :
    Clock.Walker.Clear s := by
  rw [prepare p c n b e] at a
  intro t _ j _
  exact Clock.Walker.readback a.motion (top p c n b) (support p c n e b) t j

theorem due (e : k%2=0) (a : Stream s (code.row (input p c n b))) (t : Nat) :
    Clock.Walker.track s t=.back 0 ↔ ∃ i, t=tick p c n b i := by
  rw [Clock.Walker.returns (clean p c n b e a)]
  rw [prepare p c n b e] at a
  simpa only [Clock.date,Nat.zero_add,tick] using
    Clock.due (live p c n e b) a.motion (top p c n b) (g:=0) (Ruler.origin _).symm t

theorem observe (e : k%2=0) (a : Stream s (code.row (input p c n b))) (i : Nat) :
    let t := tick p c n b i
    let v := Clock.align (s t)
    let d := source p c i
    Clock.Walker.track s t=.back 0 ∧ report v=⟨k,p,d⟩ ∧ bit v=expected p d ∧
      (fire (s t) (Clock.Walker.track s t)=true ↔ Two.stopped p d) := by
  have y := (due p c n b e a _).mpr ⟨i,rfl⟩
  rw [prepare p c n b e] at a
  have g := Clock.read_at (live p c n e b) a.motion (top p c n b) (g:=0)
    (Ruler.origin _).symm i
  rw [Clock.date,Nat.zero_add] at g
  refine ⟨y,g.1,g.2.1,?_⟩
  rw [Clock.Walker.fire,y]
  exact g.2.2.1

theorem exact (e : k%2=0) (a : Stream s (code.row (input p c n b))) (t : Nat) :
    fire (s t) (Clock.Walker.track s t)=true ↔
      ∃ i, t=tick p c n b i ∧ Two.stopped p (source p c i) := by
  rw [Clock.Walker.coincide (clean p c n b e a)]
  rw [prepare p c n b e] at a
  simpa only [Clock.date,Nat.zero_add,tick] using
    Clock.all_ticks (live p c n e b) a.motion (top p c n b) (g:=0) (Ruler.origin _).symm t

theorem monotone (e : k%2=0) {i j : Nat} (l : i≤j) :
    tick p c n b i≤tick p c n b j := by
  unfold tick
  induction j with
  | zero => rw [show i=0 by omega];exact Nat.le_refl _
  | succ j ih =>
    by_cases y : i=j+1
    · rw [y];exact Nat.le_refl _
    have d := ih (by omega)
    have := (live p c n e b).schedule j
    omega

theorem diverge (e : k%2=0) {r : Nat → Crop}
    (a : Stream s (code.row (input p c n false)))
    (d : Stream r (code.row (input p c n true))) :
    let t := tick p c n false (n+1)
    (∀ i≤n, tick p c n false i=tick p c n true i) ∧
      t<tick p c n true (n+1) ∧ Clock.Walker.track s t=.back 0 ∧ Clock.Walker.track r t≠.back 0 := by
  have y (i : Nat) (l : i≤n) : tick p c n false i=tick p c n true i := by
    rw [tick,tick,(through p c n e i l).1]
  have l : tick p c n false (n+1)<tick p c n true (n+1) :=
    Nat.succ_lt_succ (delayed p c n e)
  refine ⟨y,l,(due p c n false e a _).mpr ⟨n+1,rfl⟩,?_⟩
  intro q
  obtain ⟨j,b⟩ := (due p c n true e d _).mp q
  by_cases g : j≤n
  · have f := monotone p c n true e g
    have h := y n (Nat.le_refl _)
    have z := (live p c n e false).schedule n
    unfold tick at *
    omega
  have := monotone p c n true e (show n+1≤j by omega)
  omega

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Delay
