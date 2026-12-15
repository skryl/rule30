import Rule30.WatchHeadCanalAnthemSchedule

/-! An exact check of every schedule of three assignments on each
original input. A different first low bit gives a different bound
for entry to a closed set. All tests include tick 254. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Anthem

variable (u : Choices)

def lock := if !u.input && !u.head then 377 else if !u.input || !u.head then 299 else
  if !u.left then 780 else if !u.right then 832 else if u.kept then 1469 else
  if u.added then 1547 else 1495

def third (_ z : Nat) := if u=allHigh then true else
  inspect sleeps (lock u-254) 254 (Chime.put (Chime.put z 293 u.kept) 291 u.added)
def second (_ z : Nat) :=
  inspect (third u) 136 118 (Chime.put (Chime.put z 163 u.left) 157 u.right)
def firstStep (_ z : Nat) :=
  inspect (second u) 100 18 (Chime.put z 64 u.head)

set_option maxRecDepth 20000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem checked : inspect (firstStep u) 18 0 (seed u.input)=true := by
  rcases u with ⟨a,b,c,d,e,f⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide +kernel

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Anthem
