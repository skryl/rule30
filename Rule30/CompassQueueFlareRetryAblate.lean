import Rule30.CompassQueueFlareRetryOrdinary

/-! Independent one-cell interventions on all successful
writers and generated heads. For either original first bit,
only the generated report disappears. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Retry.Anchor.Duet

def writer (a : Bool) := 2*middle a
def writerSite (a : Bool) := if a then 68 else 69
def child (a : Bool) := 2*last a true
def edited (a : Bool) (t j : Nat) := Copy.flip (run (start a true) t) ↑j

def erased (a : Bool) (t j : Nat) :=
  scan a false (3465-t) t (orbit (fuel a true) t ^^^ 2^(j+10))

variable (a : Bool)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem atWriter : erased a (writer a) (writerSite a)=true := by
  cases a <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem atChild : erased a (child a) 846=true := by
  cases a <;> decide +kernel

theorem drop {t j k : Nat} (q : erased a t j=true) (l : t≤11*k)
    (g : (↑k:Int)+31+↑(11*k-t:Nat)<↑j) (u : Nat) :
    alarm.fires (run (edited a t j) u) ↔ a=true ∧ t+u=221 := by
  have w : Along (edited a t j) t :=
    vetoWind (prepared _) l g
  have r := checked (a:=a) (b:=false) w (still (fuel a true) t j) q u
  simpa using r

theorem writerEdit (u : Nat) :
    alarm.fires (run (edited a (writer a) (writerSite a)) u) ↔ a=true ∧ writer a+u=221 :=
  drop a (k:=1) (atWriter a) (by cases a <;> decide) (by cases a <;> decide) u

theorem childEdit (u : Nat) :
    ¬alarm.fires (run (edited a (child a) 846) u) := by
  rw [drop a (k:=72) (atChild a) (by cases a <;> decide) (by cases a <;> decide)]
  have e : 786≤child a := by cases a <;> decide
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Retry.Anchor.Duet
