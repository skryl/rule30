import Rule30.CompassPilotTape

/-!
The observer threads a 70-way state through the released letters.
At the first end symbol it latches the acceptance bit. For every
pilot input, on either original board, the result is equivalent to
ever marking. This does not require a source configuration as input.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Pilot
open Pulse (Word)
open Plan (pilot)

def advance (i : Key) : Option Bool → Key
  | none => i
  | some b => transition i b

def state (u : Tape) : Nat → Key
  | 0 => 0
  | n+1 => advance (state u n) (u n)

def alarm (u : Tape) (n : Nat) :=
  (u n).isNone && flag (state u n)

theorem consumed {u : Tape} {w : Word}
    (h : ∀ n, u n=(w.drop n).head?) (n : Nat) :
    state u n=(w.take n).foldl transition 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [state,ih,h]
    by_cases a : n<w.length
    · rw [List.take_succ_eq_append_getElem a,List.foldl_append,
        ←List.getElem_cons_drop_succ_eq_drop a,List.head?_cons]
      rfl
    rw [List.drop_eq_nil_of_le (by omega),List.take_of_length_le (by omega : w.length≤n),
      List.take_of_length_le (by omega : w.length≤n+1)]
    rfl

theorem exact {u : Tape} {w : Word}
    (h : ∀ n, u n=(w.drop n).head?) (n : Nat) :
    alarm u n=true ↔ w.length≤n ∧ marked w := by
  rw [alarm,h,consumed h,Bool.and_eq_true]
  by_cases a : w.length≤n
  · rw [List.drop_eq_nil_of_le a,List.take_of_length_le a,correct]
    simp [a]
  have z : n<w.length := by omega
  rw [←List.getElem_cons_drop_succ_eq_drop z,List.head?_cons]
  simp [a]

abbrev Scanner := Key × Option Bool
def light (x : Scanner) := x.2.isNone && flag x.1

def feedQ (s : Scanner) (p : Pair) : Scanner :=
  (advance s.1 s.2,letter p)

def feedR (s : Scanner) (p : Pair) : Scanner :=
  (advance s.1 s.2,s.2.bind (fun b => followingBit b p))

def scanQ (q : Queue.Panel) (x : Row) : Nat → Scanner
  | 0 => (0,letter (inputs q x 0))
  | n+1 => feedQ (scanQ q x n) (inputs q x (3*(n+1)))

def scanR (x : Row) : Nat → Scanner
  | 0 => (0,Ring.Sensor.head (Ring.Sensor.column x))
  | n+1 => feedR (scanR x n) (inputs HeadPilot.q x (4*n))

theorem stageQ (q : Queue.Panel) (x : Row) (n : Nat) :
    scanQ q x n=(state (queue q x) n,queue q x n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [scanQ,ih];rfl

theorem stageR (x : Row) (n : Nat) :
    scanR x n=(state (ring x) n,ring x n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [scanR,ih];rfl

def alarmQ (x : Row) (n : Nat) :=
  light (scanQ (Queue.panel pilot.prog) x n)

def alarmR (x : Row) (n : Nat) := light (scanR x n)

theorem queueAlarm (w : Word) (n : Nat) :
    alarmQ ((Queue.code pilot.prog).row w) n=true ↔ w.length≤n ∧ marked w := by
  rw [alarmQ,stageQ]
  exact exact (installedQ _ _) n

theorem ringAlarm (w : Word) (n : Nat) :
    alarmR (Ring.code.row w) n=true ↔ w.length≤n ∧ marked w := by
  rw [alarmR,stageR]
  exact exact (atR _) n

theorem ringSignal (w : Word) :
    Halts CTS.next pilot.marked (CTS.initial pilot.prog w) ↔
      ∃ n, alarmR (Ring.code.row w) n=true := by
  simp only [ringAlarm]
  exact ⟨fun h => ⟨w.length,Nat.le_refl _,h⟩,fun ⟨_,_,h⟩ => h⟩

theorem queueSignal (w : Word) :
    Halts CTS.next pilot.marked (CTS.initial pilot.prog w) ↔
      ∃ n, alarmQ ((Queue.code pilot.prog).row w) n=true := by
  simp only [queueAlarm]
  exact ⟨fun h => ⟨w.length,Nat.le_refl _,h⟩,fun ⟨_,_,h⟩ => h⟩

end Rule30.Rotor.Front.Pair.Compass.Pilot
