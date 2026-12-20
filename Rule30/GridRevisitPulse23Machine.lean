import Rule30.GridRevisitPulse23Window

/-!
A reflected transition table. Each checked edge advances the physical profile one ray, retaining every still possible suffix.
-/
namespace Rule30.Grid.Revisit.Pulse23
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
set_option maxHeartbeats 13000000
set_option maxRecDepth 8000
set_option Elab.async false

namespace Restart

abbrev Edge := Option (Trace × Nat)
structure Group where
  words : List Nat
  low : Edge := none
  high : Edge := none

def Group.members (s : Group) : Family := s.words.map (unpack 5)
def Group.next (s : Group) (b : Bool) := if b then s.high else s.low
abbrev Machine := List Group

def slot (t : Machine) (i : Nat) := t[i]?.getD { words := [] }

def safe (t : Machine) (s : Group) (b : Bool) : Bool :=
  match s.next b with
  | none => true
  | some (g,j) => accepts s.members b g (slot t j).members

def verify (t : Machine) (s : Group) := safe t s false && safe t s true
def complete (t : Machine) := t.all (verify t)

variable {t : Machine} {i j : Nat} {g : Trace} {b : Bool}

theorem certain (a : complete t=true) (c : (slot t i).next b=some (g,j)) :
    accepts (slot t i).members b g (slot t j).members=true := by
  have v : safe t (slot t i) b=true := by
    have f : verify t (slot t i)=true := by
      unfold slot
      cases q : t[i]? with
      | none => rfl
      | some s => exact List.all_eq_true.mp a s (List.mem_of_getElem? q)
    cases b
    · exact (Bool.and_eq_true _ _).mp f |>.1
    · exact (Bool.and_eq_true _ _).mp f |>.2
  simpa [safe,c] using v

def verifies (t : Machine) (k d : Nat) (w : Nat) (p : Trace) (i : Nat) (q : Trace) (j : Nat) : Bool :=
  match d with
  | 0 => p == q && i == j
  | d+1 =>
    let b := w.testBit k
    match (slot t i).next (atEnd p b) with
    | none => false
    | some (g,r) => verifies t (k+1) d w (cross p b++g) r q j

theorem drive {x : Tape} {n k l d w : Nat} {p q : Trace}
    (a : complete t=true) (y : Window x n l w.testBit)
    (z : k+d≤l) (h : Held x (n+k) p (slot t i).members)
    (v : verifies t k d w p i q j=true) :
    Held x (n+(k+d)) q (slot t j).members := by
  induction d generalizing k p i with
  | zero =>
    rw [verifies,Bool.and_eq_true,beq_iff_eq,beq_iff_eq] at v
    exact v.1 ▸ v.2 ▸ h
  | succ d ih =>
    rw [verifies] at v
    cases e : (slot t i).next (atEnd p (w.testBit k)) with
    | none => simp [e] at v
    | some edge =>
      obtain ⟨s,r⟩ := edge
      have c := ray h (y k (by omega)) (certain a e)
      rw [Nat.add_assoc] at c
      rw [show k+(d+1)=k+1+d by omega]
      apply ih (by omega) c
      simpa [e] using v

end Restart

end Rule30.Grid.Revisit.Pulse23
