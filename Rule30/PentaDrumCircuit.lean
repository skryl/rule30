import Rule30.PentaDrumLine

namespace Rule30.Penta.Drum
open Rule30.Two.Feedback
open Rule30.Two.Feedback.Five (Held Live packet load act eval)
open Five.Dwell (profile)
open HiddenTile.Ivy.Fifo (Word)
open Rail (Pair Frame Slot frame pair remove dual)
set_option Elab.async false
set_option maxRecDepth 4096
variable {x y : Row} {s t : Digit} {b c : Bool} {u v : Word}
variable {P : Tape} {L : List Slot}
open Cord (Ready runPlain record play plain symbol step tap)
variable {z : Slot} {p q : Pair}

abbrev Core := Row × Pair

def core (B : Board) : Core := (B.raw,B.old)

/-- Input pins are one marker pair and five data pairs. The circuit
has no access to the visit index, queue length, or previous tape. -/
def circuit (P : Tape) (q : Core) (p : Packet) : Core × Train × Bool :=
  let out := hit P ⟨q.1,q.2,[]⟩ p []
  (core out.1,out.1.queue,out.2)

def result (P : Tape) (r : Nat → Core) (w : Nat → Packet) (j : Nat) :=
  (circuit P (r j) (w j)).2.2

/-- A signal-level constraint on streams. The long wires are external. -/
structure Connected (P A : Tape) (r : Nat → Core) (w : Nat → Packet) : Prop where
  boot : r 0=core (start A)
  initial : ∀j,j<A.length+1 → some (w j)=(start A).queue[j]?
  clock : ∀j,r (j+1)=(circuit P (r j) (w j)).1
  line : ∀j i,i<P.length+3 → some (w (arrival P A j i))=(circuit P (r j) (w j)).2.1[i]?

def rows (P A : Tape) (j : Nat) := core (walk P j (start A))
def input (P A : Tape) (j : Nat) : Packet :=
  (walk P j (start A)).queue[0]?.getD (dual false,[])

theorem first (P A : Tape) (j : Nat) :
    ∃U,(walk P j (start A)).queue=input P A j::U := by
  have e := depth P A j
  unfold input
  cases f : (walk P j (start A)).queue with
  | nil => rw [f,List.length_nil,size] at e;omega
  | cons p U => exact ⟨U,rfl⟩


theorem pin (P A : Tape) (j : Nat) :
    some (input P A j)=(walk P j (start A)).queue[0]? := by
  obtain ⟨_,e⟩ := first P A j
  rw [e];rfl

theorem connected (P A : Tape) : Connected P A (rows P A) (input P A) := by
  refine ⟨rfl,?_,?_,?_⟩
  · intro j l
    have a : j<(start A).queue.length := by
      simpa [start,beginAt,loadSlots,tag] using l
    rw [pin,earlier P _ _ a]
  · intro j
    obtain ⟨_,e⟩ := first P A j
    rw [rows,travel]
    change core (visit P (walk P j (start A))).1=_
    rw [visit,e]
    rfl
  intro j i l
  obtain ⟨_,e⟩ := first P A j
  rw [pin,delivery _ _ _ _ l e]
  rfl

theorem measured (P A : Tape) (j : Nat) :
    pulse P (start A) j=result P (rows P A) (input P A) j := by
  obtain ⟨_,e⟩ := first P A j
  rw [pulse,visit,e]
  simp only [result,circuit,rows,hit,core]


end Rule30.Penta.Drum
