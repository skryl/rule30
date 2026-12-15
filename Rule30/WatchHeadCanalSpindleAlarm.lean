import Rule30.WatchHeadCanalSpindle

/-! Ordinary forward lock and first-loss certificates. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Spindle
open Watched.Control.Seven.Edge
open Sound
set_option maxRecDepth 16000
set_option maxHeartbeats 10000000
set_option Elab.async false

def attempts : Case → Nat
  | .one true => 25
  | .pair false true => 29
  | .pair true true => 32
  | .triple false false true => 43
  | .triple false true false => 17
  | .triple false true true => 13
  | .triple true false false => 36
  | .triple true false true => 128
  | .triple true true _ => 32
  | _ => 0

def lockAt : Case → Nat
  | .empty | .one false => 39
  | .pair false false => 91
  | .pair true false => 52
  | .triple false false false => 273
  | _ => 0

def arrival (s : Case) := Port.test (attempts s)+8
def verify (s : Case) :=
  if positive s then inspect Needle.firesAt (arrival s-1) 0 (fuel s)
  else inspect sleeps (lockAt s) 0 (fuel s)

theorem verified (s : Case) : verify s=true := by
  cases s with
  | empty => decide +kernel
  | one a => cases a <;> decide +kernel
  | pair a b => cases a <;> cases b <;> decide +kernel
  | triple a b c => cases a <;> cases b <;> cases c <;> decide +kernel

variable (s : Case)

theorem first (h : positive s=true) : Watched.Control.First (start s) (arrival s-1) := by
  have a := verified s
  rw [verify,if_pos h] at a
  exact Needle.fire a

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

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Spindle
