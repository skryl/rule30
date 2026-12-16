import Rule30.MovingReelWeaveSource
import Rule30.CompassGrowthCounterRaceDivisionEdit

/-!
All requests are installed, including every request after a possible
early exit. Each operand adds one unit to the contact index when high.
The last cold request pins the size of the patch for a given length.
-/
namespace Rule30.MovingReel.Weave
open Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race
open Rotor.Front.Pair.Compass.Growth.Counter.Stop (detector)
open Cancel.Feedback
open Cascade (Ready Spaced gap)
open Cascade.Division (Gate openAt)

def firstSlot (n : Nat) := 13*n+2
def slot (n : Nat) (c : Cell) := firstSlot n+c.1.toNat+c.2.toNat
def slots : Nat → Data → List Nat
  | n, [] => [firstSlot n]
  | n, c::v => slot n c::slots (n+1) v
def seed (u : Data) := Cascade.board 0 0 (slots 0 u)
def contact (n : Nat) (c : Cell) := visit 0 (slot n c)
def request (n : Nat) := 477+143*n

theorem range (n : Nat) (c : Cell) : firstSlot n≤slot n c ∧ slot n c≤firstSlot n+2 := by
  unfold slot
  cases c.1 <;> cases c.2 <;> simp [Bool.toNat] <;> omega

theorem readSlot (n : Nat) (c : Cell) :
    send (phase (slot n c))=decide (c.1≠c.2) := by
  have e : phase (slot n c)=phase (2+c.1.toNat+c.2.toNat) := by
    apply Fin.ext;dsimp [phase,slot,firstSlot];omega
  rw [e]
  rcases c with ⟨a,b⟩
  cases a <;> cases b <;> decide +kernel

theorem finalSlot (n : Nat) : send (phase (firstSlot n))=false :=
  (readSlot n (false,false)).trans (by decide)

theorem nextRoom (n : Nat) (c : Cell) :
    openAt 0 (finish 0 (slot n c)) (firstSlot (n+1)) := by
  have e := (range n c).2
  unfold firstSlot at *
  unfold openAt Cascade.Division.alignment finish visit
  constructor <;> omega

variable {s n : Nat} {z : Row} {u v : Data} {c : Cell}

theorem spaced (h : openAt 0 s (firstSlot n)) (v : Data) : Spaced 0 s (slots n v) := by
  induction v generalizing s n with
  | nil => exact ⟨h.2,True.intro⟩
  | cons c v ih =>
    have f := h.2
    have g := (range n c).1
    exact ⟨by unfold visit at *;omega,ih (nextRoom n c)⟩

theorem planned (u : Data) : Spaced 0 (Cancel.meet 0) (slots 0 u) :=
  spaced (n:=0) (Cascade.Division.begin_at 0) _

theorem reports (u : Data) (n : Nat) :
    (∃i∈slots n u,send (phase i)=true) ↔ equal u=false := by
  induction u generalizing n with
  | nil => simp [slots,finalSlot,equal]
  | cons c u ih =>
    rw [slots,show equal (c::u)=((c.1==c.2) && equal u) by rfl]
    simp [readSlot,ih]
    by_cases h : c.1=c.2 <;> simp [h]

theorem correct (u : Data) :
    detector.eventually (seed u) ↔ ForwardLoom.Bobbin.Fifo.Depth.stops (input u) := by
  rw [seed,Cascade.verdict _ _ _ (planned _),reports,outcome]
  simp

theorem span (h : openAt 0 s (firstSlot n)) (u : Data) :
    s+Cascade.span 0 s (slots n u)=finish 0 (firstSlot (n+u.length)) := by
  induction u generalizing s n with
  | nil =>
    simp only [slots,Cascade.span,Nat.add_zero,List.length_nil]
    exact Cascade.gap_end (Nat.le_trans (Nat.le_add_right _ _) h.2)
  | cons c u ih =>
    have q := (spaced h (c::u))
    rw [slots,Spaced] at q
    rw [slots,Cascade.span,←Nat.add_assoc,Cascade.gap_end (by omega),ih (nextRoom n c),
      List.length_cons,show n+1+u.length=n+(u.length+1) by omega]

theorem extent (u : Data) : Cascade.length 0 (slots 0 u)=457+143*u.length := by
  rw [Cascade.length,span (n:=0) (Cascade.Division.begin_at 0)]
  unfold finish visit firstSlot Cancel.base
  omega

end Rule30.MovingReel.Weave
