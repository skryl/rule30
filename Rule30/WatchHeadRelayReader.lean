import Rule30.WatchHeadRelayTrial

/-!
A deterministic observer. The end signal is reached after a
bounded number of columns. Each launch fixes the next duration
directly. Any valid initial left support bound works, including
one with arbitrary zero padding.
-/
namespace Rule30.HeadRelay
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Plan (Target)
open HeadRom (span)
open Ruler (frame)

def width (m : Nat) := 5*(m+2)
def endIndex (m : Nat) (x : Row) :=
  Odometer.first (fun i => !HeadRom.read (readout m x) (1+5*i)) (width m)
def duration (m : Nat) (x : Row) (B : Nat) :=
  if x 12 then 0 else command m x B (endIndex m x)

def ticks (m : Nat) (x : Row) (B : Nat) : Nat → Nat
  | 0 => 0
  | n+1 =>
    let t := ticks m x B n
    t+duration m (frame x t) (B+2*t)

def sample (m : Nat) (x : Row) (B n : Nat) := frame x (ticks m x B n)

theorem fitsColumns (p : Target) (j : Nat) (b : Bool) :
    span (emit p j b)≤width (length p) := by
  have h : size p≤length p := Nat.le_mul_of_pos_right _ p.prog.positive
  have l : (emit p j b).length≤size p := by
    rw [emit,effect]
    split
    · split
      · split
        · rw [lengthToken];exact Nat.le_refl _
        split
        · rw [lengthToken];exact Nat.le_refl _
        exact Nat.zero_le _
      exact Nat.zero_le _
    exact Nat.zero_le _
  rw [span,width]
  split <;> omega

theorem endAt (p : Target) (u : Word) (j : Nat) (b : Bool) (w : Word) :
    endIndex (length p) (row p u j (b::w))=span (emit p j b) := by
  have g := endLine p u j b w
  apply Tally.found (fitsColumns p j b)
  · dsimp only;rw [g.1];rfl
  intro i l
  dsimp only
  rw [g.2 _ l];rfl

theorem delayAt (p : Target) (u : Word) (j : Nat) (b : Bool) (w : Word)
    {B : Nat} (h : Span.covers (row p u j (b::w)) B) :
    duration (length p) (row p u j (b::w)) B=elapsed p u j b w := by
  rw [duration,empty,endAt,if_neg (by simp),issued _ _ _ _ _ h]

theorem advance {p : Target} {u : Word} {v : Frame} {x : Row} {B : Nat}
    (h : State p u v x B) :
    let t := duration (length p) x B
    State p u (step p v) (frame x t) (B+2*t) ∧ (t=0 ↔ Empty v) := by
  obtain ⟨rfl,c⟩ := h
  cases v with
  | mk j w =>
    dsimp only at c ⊢
    cases w with
    | nil =>
      have e : duration (length p) (row p u j []) B=0 := by rw [duration,empty];rfl
      rw [e,Ruler.origin,Nat.mul_zero,Nat.add_zero]
      exact ⟨⟨rfl,c⟩,iff_of_true rfl rfl⟩
    | cons b w =>
      rw [delayAt p u j b w c]
      have e : 0<elapsed p u j b w := Nat.lt_of_le_of_lt (Nat.zero_le _) (progress ..)
      exact ⟨nextState (v:=(j,b::w)) ⟨rfl,c⟩ ((unique _ _ _ _ _ c _).mpr rfl),
        iff_of_false (Nat.ne_of_gt e) (by simp [Empty])⟩

theorem loop {p : Target} {u : Word} {v : Frame} {x : Row} {B : Nat}
    (h : State p u v x B) (n : Nat) :
    State p u (run p v n) (sample (length p) x B n) (B+2*ticks (length p) x B n) := by
  induction n with
  | zero => simpa [run,sample,ticks,iterateSource,Ruler.origin] using h
  | succ n ih =>
    have e := (advance ih).1
    rw [add p v n 1,sample,ticks,Ruler.add,Nat.mul_add,←Nat.add_assoc]
    exact e

theorem startState (p : Target) (u : Word) {B : Nat} (h : Span.covers ((encoding p).row u) B) :
    State p u (enter p 0 u) ((encoding p).row u) B :=
  ⟨(init p u).1,h⟩

theorem detected (p : Target) (u : Word) {B : Nat} (h : Span.covers ((encoding p).row u) B) :
    Halts CTS.next p.marked (CTS.initial p.prog u) ↔
      ∃ n,alarm (length p) (sample (length p) ((encoding p).row u) B n)=true := by
  rw [report,Halts]
  exact exists_congr (fun n => (flags (loop (startState p u h) n)).1.symm)

theorem stopped (p : Target) (u : Word) {B : Nat} (h : Span.covers ((encoding p).row u) B) :
    Halts CTS.next CTS.halted (CTS.initial p.prog u) ↔
      ∃ n,sample (length p) ((encoding p).row u) B n 12=true := by
  rw [drained,Halts]
  exact exists_congr (fun n => (flags (loop (startState p u h) n)).2.symm)

end Rule30.HeadRelay
