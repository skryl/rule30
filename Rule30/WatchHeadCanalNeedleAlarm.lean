import Rule30.WatchHeadCanalNeedle

/-! All seven original trajectories. Every successful run passes
at least twenty-two ordinary trials at the period-thirteen port.
The three-bit pin assignment is the only initialization. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Needle
open Watched.Control.Seven.Edge
open Sound
set_option maxRecDepth 16000
set_option maxHeartbeats 10000000
set_option Elab.async false

def attempts : Case → Nat
  | .pair false true => 22
  | .pair true false => 80
  | .pair true true => 36
  | _ => 0

def lockAt : Case → Nat
  | .empty => 156
  | .zero => 208
  | .one => 403
  | .pair false false => 364
  | _ => 0

def arrival (s : Case) := Port.test (attempts s)+8
def firesAt (t z : Nat) := (!clock t) && z.testBit 0
def verify (s : Case) :=
  if positive s then inspect firesAt (arrival s-1) 0 (fuel s)
  else inspect sleeps (lockAt s) 0 (fuel s)

theorem verified (s : Case) : verify s=true := by
  cases s with
  | empty | zero | one => decide +kernel
  | pair a b => cases a <;> cases b <;> decide +kernel

theorem fire {z t k : Nat} (h : inspect firesAt k t z=true) :
    Watched.Control.First (lay 0 t z) k := by
  obtain ⟨a,y,e,r⟩ := inspected h 0
  refine ⟨(atZero _).mpr ?_,fun i l g => (a.1 i l).2 ((atZero _).mp g)⟩
  rw [r,hit,(lower _ _ _).current,top]
  simpa [firesAt] using e

variable (s : Case)

theorem first (h : positive s=true) : Watched.Control.First (start s) (arrival s-1) := by
  have a := verified s
  rw [verify,if_pos h] at a
  exact fire a

theorem dark (h : positive s=false) : ¬Watched.alarm.eventually (start s) := by
  have a := verified s
  rw [verify,h,if_neg (by decide)] at a
  exact absent (silent a (site 0))

theorem armed : Port.Armed (start s) := by
  refine ⟨base s,?_⟩
  intro i l g
  cases h : positive s
  · exact dark s h ⟨_,g⟩
  exact (first s h).2 _ (by unfold arrival Port.test;omega) g

theorem sound (h : positive s=true) : Break (start s) (arrival s) := by
  have a := Sound.failure (base s) (first s h) (by unfold arrival Port.test;omega)
    (by unfold arrival Port.test;omega)
  rwa [Nat.sub_add_cancel (by unfold arrival Port.test;omega)] at a

theorem forever (h : positive s=false) : Rings (start s) := Sound.quiet (base s) (dark s h)

theorem breaks : Failed (start s) ↔ positive s=true := by
  cases h : positive s
  · exact iff_of_false (forever s h).safe.2 (by decide)
  exact iff_of_true (sound s h).failed rfl

theorem alarm : alarmBit.eventually (start s) ↔ positive s=true := by
  rw [(Port.characterize (armed s)).1,←(Port.characterize (armed s)).2.1,breaks]

theorem samples (h : positive s=true) :
    Port.Clear (start s) (attempts s) ∧ Port.sample (start s) (attempts s)=false :=
  Port.necessary (armed s) (n:=attempts s) (sound s h)

theorem cold (h : positive s=false) : ∀k,Port.sample (start s) k=true :=
  (Port.characterize (armed s)).2.2.mp (forever s h)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Needle
