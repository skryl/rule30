import Rule30.CompassGrowthCounterTimerInput

/-!
The fixed detector and the one-cursor interpreter use the same
ordinary physical trajectory. Both bit values leave all source
states intact, but their adaptive observation schedules differ.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Timer
open Clock (Crop Stream)
open Clock.Walker (fire)

variable {k : Nat} (p : Program k) (c : State k) (n t : Nat) (b : Bool)
  {s : Nat → Crop}

def tick (i : Nat) := elapsed (row p c n t b) i+1

theorem live (e : k%2=0) : Live p c (row p c n t b) :=
  (Fast.Timer.through (program p) (save p c) n t (Delay.parity e) b).1

theorem stream :
    Stream (fun i => Clock.translate (Clock.sample (row p c n t b) i) (offset p c n t))
      (code.row (input p c n t b)) := by
  rw [prepare]
  exact Clock.translated (Clock.stream (support p c n t b)) _

theorem motion (a : Stream s (code.row (input p c n t b))) :
    Clock.Motion s (row p c n t b).data := by
  rw [prepare] at a
  exact a.shifted

theorem clean (a : Stream s (code.row (input p c n t b))) : Clock.Walker.Clear s := by
  intro i _ j _
  exact Clock.Walker.readback (motion p c n t b a) (top p c n t b) (support p c n t b) i j

theorem due (e : k%2=0) (a : Stream s (code.row (input p c n t b))) (i : Nat) :
    Clock.Walker.track s i=.back 0 ↔ ∃ j, i=tick p c n t b j := by
  rw [Clock.Walker.returns (clean p c n t b a)]
  simpa only [Clock.date,Nat.zero_add,tick] using
    Clock.due (live p c n t b e) (motion p c n t b a) (top p c n t b)
      (g:=0) (Ruler.origin _).symm i

theorem observe (e : k%2=0) (a : Stream s (code.row (input p c n t b))) (i : Nat) :
    let r := tick p c n t b i
    let v := Clock.align (s r)
    let d := source p c i
    Clock.Walker.track s r=.back 0 ∧ report v=⟨k,p,d⟩ ∧ bit v=expected p d ∧
      (fire (s r) (Clock.Walker.track s r)=true ↔ Two.stopped p d) := by
  have y := (due p c n t b e a _).mpr ⟨i,rfl⟩
  have g := Clock.read_at (live p c n t b e) (motion p c n t b a)
    (top p c n t b) (g:=0) (Ruler.origin _).symm i
  rw [Clock.date,Nat.zero_add] at g
  refine ⟨y,g.1,g.2.1,?_⟩
  rw [Clock.Walker.fire,y]
  exact g.2.2.1

theorem exact (e : k%2=0) (a : Stream s (code.row (input p c n t b))) (i : Nat) :
    fire (s i) (Clock.Walker.track s i)=true ↔
      ∃ j, i=tick p c n t b j ∧ Two.stopped p (source p c j) := by
  rw [Clock.Walker.coincide (clean p c n t b a)]
  simpa only [Clock.date,Nat.zero_add,tick] using
    Clock.all_ticks (live p c n t b e) (motion p c n t b a) (top p c n t b)
      (g:=0) (Ruler.origin _).symm i

theorem same (e : k%2=0) (i : Nat) (l : i≤n) :
    tick p c n t false i=tick p c n t true i := by
  have f := live p c n t false e
  have g := live p c n t true e
  have y (d : Bool) := (Fast.Timer.through (program p) (save p c) n t (Delay.parity e) d).2 i l
  rw [tick,tick,(f.paths i).2,(g.paths i).2]
  exact congrArg (fun a => a+1) ((y false).trans (y true).symm)

theorem later (e : k%2=0) :
    let a := defaultBit p c n t
    tick p c n t a (n+1)<tick p c n t (!a) (n+1) := by
  let a := defaultBit p c n t
  have f := live p c n t a e
  have g := live p c n t (!a) e
  change tick _ _ _ _ a _<tick _ _ _ _ (!a) _
  rw [tick,tick,(f.paths _).2,(g.paths _).2]
  exact Nat.succ_lt_succ (Fast.Timer.delayed (program p) (save p c) n t (Delay.parity e))

theorem synchronized (e : k%2=0) :
    let w := input p c n t b
    let a := defaultBit p c n t
    (Fast.Timer.detector.fires (run (code.row w) t) ↔ b=true) ∧
      ((tick p c n t b (n+1)>tick p c n t a (n+1)) ↔ b≠a) := by
  have u := later p c n t e
  dsimp only at *
  refine ⟨(detector p c n t b).2.2,?_⟩
  cases a : defaultBit p c n t <;> rw [a] at u <;> cases b <;> simp_all

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Timer
