import Rule30.CompassGrowthCounterTimerClock

/-!
Uniformly add at most one dead label to dispense with the label-count
condition. The raw timer is distinct from the walker's halt test.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Timer.Pad
open Clock (Crop Stream)
open Clock.Walker (fire)
open Delay.Pad (program save even path stopped)

variable {k : Nat} (p : Program k) (c : State k) (n t : Nat) (b : Bool)
  {s : Nat → Crop}

def input := Timer.input (Delay.Pad.program p) (Delay.Pad.save c) n t b
def tick := Timer.tick (Delay.Pad.program p) (Delay.Pad.save c) n t b
def ordinary := defaultBit (Delay.Pad.program p) (Delay.Pad.save c) n t

theorem one_site (i : Int) :
    code.row (input p c n t false) i≠code.row (input p c n t true) i ↔ i=↑t :=
  Timer.one_site (Delay.Pad.program p) (Delay.Pad.save c) n t i

theorem detector :
    let x := code.row (input p c n t b)
    let a := ordinary p c n t
    (∀ i<t, ¬Fast.Timer.detector.fires (run x i)) ∧
      (Fast.Timer.detector.fires (run x t) ↔ b=true) ∧
      (∀ i≤n, tick p c n t false i=tick p c n t true i) ∧
      ((tick p c n t b (n+1)>tick p c n t a (n+1)) ↔ b≠a) := by
  have y := Timer.synchronized (Delay.Pad.program p) (Delay.Pad.save c) n t b (even _)
  exact ⟨(Timer.detector _ _ _ _ _).1,y.1,Timer.same _ _ _ _ (even _),y.2⟩

theorem due (a : Stream s (code.row (input p c n t b))) (i : Nat) :
    Clock.Walker.track s i=.back 0 ↔ ∃ j, i=tick p c n t b j :=
  Timer.due _ _ _ _ _ (even _) a i

theorem exact (a : Stream s (code.row (input p c n t b))) (i : Nat) :
    fire (s i) (Clock.Walker.track s i)=true ↔
      ∃ j, i=tick p c n t b j ∧ Two.stopped p (source p c j) := by
  rw [Timer.exact (Delay.Pad.program p) (Delay.Pad.save c) n t b (even _) a]
  simp only [tick,path,stopped]

theorem equivalent (a : Stream s (code.row (input p c n t b))) :
    Halts (Two.step p) (Two.stopped p) c ↔
      ∃ i, fire (s i) (Clock.Walker.track s i)=true := by
  constructor
  · rintro ⟨j,h⟩
    exact ⟨_,(exact p c n t b a _).mpr ⟨j,rfl,h⟩⟩
  rintro ⟨i,y⟩
  obtain ⟨j,_,h⟩ := (exact p c n t b a i).mp y
  exact ⟨j,h⟩

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Timer.Pad
