import Rule30.CompassRaceCheck

/-!
The observing routine has only stationary opening sites and paired
flights. Its budget covers every needed tick before any possible
next opening. Empty Queue has no successor and uses the long budget.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Race
open Pulse (Word)
open CTS (Program)
open Queue (install stop)
open Ring (row scale)

def ringAt (x : Row) (u b : Nat) :=
  winsAt Beam.trigger x 6 (-2) u five (u*(b+16)) b

def queueAt (x : Row) (r : Int) (u : Nat) (b : Option Bool) :=
  winsAt gate x r (-2) u three (u*(encode b+8)) (encode b)

theorem ringRead (j : Nat) (b : Bool) (w : Word) (n : Nat) :
    ringAt (row j (b::w)) (32*scale j) n=true ↔ n=distance b w := by
  rw [ringAt,test (ringGate j (b::w)),←starts (ringGate j (b::w))]
  change ring _ _ n ∧ _ ↔ _
  rw [ringOnly]
  exact ⟨And.left,fun e => by subst n;exact ⟨rfl,(ringWin ..).2⟩⟩

theorem queueRead (p : Program) (j : Nat) (w : Word) (b : Option Bool) :
    queueAt (install p j w) (stop p) (unit (Queue.panel p) j) b=true ↔ b=w.head? := by
  rw [queueAt,test (queueGate p j w),←starts (queueGate p j w)]
  change queue _ _ _ b ∧ _ ↔ _
  rw [queueOnly]
  exact ⟨And.left,fun e => by subst b;exact ⟨rfl,(queueWin ..).2⟩⟩

def chooseRing (x : Row) (u : Nat) : Option Nat :=
  if x 2 then none else five.find? (ringAt x u)

def chooseQueue (x : Row) (r : Int) (u : Nat) : Option Bool :=
  if queueAt x r u (some true) then some true
  else if queueAt x r u (some false) then some false else none

theorem chooseQ (p : Program) (j : Nat) (w : Word) :
    chooseQueue (install p j w) (stop p) (unit (Queue.panel p) j)=w.head? := by
  simp only [chooseQueue,queueRead]
  rcases w.head? with _|(_|_) <;> simp

theorem chooseR (j : Nat) (b : Bool) (w : Word) :
    chooseRing (row j (b::w)) (32*scale j)=some (distance b w) := by
  rw [chooseRing,Ring.empty,List.isEmpty_cons,if_neg (by decide)]
  have p := entry b w
  simp only [five,List.mem_cons,List.not_mem_nil,or_false] at p
  have v (n : Nat) : ringAt (row j (b::w)) (32*scale j) n=decide (n=distance b w) := by
    rw [Bool.eq_iff_iff,ringRead,decide_eq_true_iff]
  simp only [five,List.find?_cons,v]
  rcases p with e|e|e|e|e <;> rw [e] <;> rfl

theorem emptyR (j : Nat) : chooseRing (row j []) (32*scale j)=none := by
  rw [chooseRing,Ring.empty,List.isEmpty_nil,if_pos rfl]

theorem popQ (p : Program) (j : Nat) (w : Word) (b : Option Bool) (t : Nat) :
    chooseQueue (install p j w) (stop p) (unit (Queue.panel p) j)=b ∧
      t=Queue.skip j (b.getD false) ↔ (Queue.panel p).Pop (install p j w) j b t := by
  rw [chooseQ,←queuePopExact,queuePop,←unit,queueOnly,eq_comm (a:=b)]

theorem popR (j : Nat) (w : Word) (t : Nat) :
    (chooseRing (row j w) (32*scale j)).map (scale j*·)=some t ↔
      Ring.Pop (row j w) j t := by
  cases w with
  | nil => rw [emptyR];exact iff_of_false (by simp) (Ring.noPop _ _ _)
  | cons b w =>
    rw [chooseR]
    change some (scale j*distance b w)=some t ↔ _
    rw [Option.some.injEq]
    constructor
    · rintro rfl;exact Ring.pop ..
    exact fun g => (Ring.unique (Ring.pop ..) g).2

end Rule30.Rotor.Front.Pair.Compass.Race
