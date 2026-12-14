import Rule30.CompassRingDelayed

/-!
The delayed-family test has four states once supplied with the fixed
list of observation dates and comparison bits. This distinction
matters. A clock and its reference are additional observer resources.
Neither is assumed to arise from the measured column itself.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Ring.Sensor
open Window (tape)
open CTS (next initial)

abbrev State4 := Option (Fin 3)

def dial (n : Nat) : Fin 3 := ⟨n%3,by omega⟩

def inc (a : Fin 3) := dial (a.val+1)

def reference (n : Nat) (b : Bool) := read (zeros (n+1)) (date n b)

def initialState (v : Bool) : State4 := if v then some 0 else none

def advance (s : State4) (sample expected : Bool) : State4 :=
  if sample=expected then none else s.map inc

def accept (s : State4) (sample expected : Bool) :=
  s == some 1 && sample == expected

def before (z : Trace) : Nat → State4
  | 0 => initialState (z 0)
  | n+1 => advance (before z n) (z (date n false)) (reference n false)

def emit (z : Trace) (n : Nat) :=
  accept (before z n) (z (date n false)) (reference n false)

theorem sample (z : Trace) (n : Nat) (b : Bool) :
    compareAt z (zeros n) false b=(z (date n b) != reference n b) := by
  rw [compareAt,size,reference,more]

theorem initialReady (z : Trace) : past z 0=z 0 := by
  simp only [past,head,List.range_zero,List.all_nil,Bool.and_true]
  cases z 0 <;> cases z 1 <;> rfl

theorem dialStep (n : Nat) : inc (dial n)=dial (n+1) := by
  apply Fin.ext
  dsimp only [inc,dial]
  omega

theorem state (z : Trace) (n : Nat) :
    before z n=if past z n then some (dial n) else none := by
  induction n with
  | zero =>
    rw [before,initialState,initialReady]
    rfl
  | succ n ih =>
    rw [before,ih,advance]
    simp only [longer,keep,sample]
    by_cases eq : z (date n false)=reference n false
    · simp [eq]
    split <;> simp_all [dialStep]

theorem fast (z : Trace) (n : Nat) : emit z n=alarm z n := by
  have e : decide (n%3=1)=(dial n == 1) := by
    rw [Bool.eq_iff_iff,decide_eq_true_iff,beq_iff_eq,Fin.ext_iff]
    rfl
  rw [emit,state,accept,alarm,stop,keep,sample,e]
  cases past z n <;> cases z (date n false) <;> cases reference n false <;> simp

theorem confirmed (z : Trace) (n : Nat) :
    (emit z n && (z (date n true) != reference n true))=report z n := by
  rw [fast,report,one,alarm,sample]
  simp only [Bool.and_assoc,Bool.and_left_comm,Bool.and_comm]

theorem exact (b : Bool) (d : Nat) :
    Halts next Plan.pilot.marked (initial Plan.pilot.prog (tape b d)) ↔
      ∃ n, emit (read (tape b d)) n=true := by
  simp only [fast,exactAlarm]

theorem finite {z y : Trace} {n : Nat}
    (h : z 0=y 0) (g : ∀ j≤n, z (date j false)=y (date j false)) :
    emit z n=emit y n := by
  have u (j : Nat) (le : j≤n) : before z j=before y j := by
    induction j with
    | zero => rw [before,before,h]
    | succ j ih => rw [before,before,ih (by omega),g j (by omega)]
  rw [emit,emit,u _ (by omega),g _ (by omega)]

theorem causal {z y : Trace} {n : Nat} (g : ∀ j≤date n false, z j=y j) :
    emit z n=emit y n := by
  apply finite (g _ (Nat.zero_le _))
  intro j le
  apply g
  rcases Nat.eq_or_lt_of_le le with h|h
  · simp [h]
  exact Nat.le_of_lt (order (by simp [band];omega))

end Rule30.Rotor.Front.Pair.Compass.Ring.Sensor
