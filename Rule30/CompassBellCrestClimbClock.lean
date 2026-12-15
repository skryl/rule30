import Rule30.CompassBellCrestClimbValid

/-!
A single phase and a signed sum evolve independently of all
slot paths. Nonzero offsets use just two finite sums, after
which phase is stationary and every padded slot is empty.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Climb.Path
open Pulse (Word)
open Plan (Target Slot erase)

def clock (w : Word) : Nat → Phase × Int
  | 0 => (start w, ((original w).map amount).sum)
  | d+1 =>
    let (q,r) := clock w d
    (lane q r,scale q r)

def final (w : Word) :=
  lane (clock w 1).1 ((hits (start w) (line w)).map amount).sum

def phaseAt (w : Word) : Nat → Phase
  | 0 => phase false
  | d+1 => if (start w).val%7=0 ∨ d<2 then (clock w d).1 else final w

variable {w : Word} {d : Nat}

theorem initial (w : Word) :
    Matches (current w 1) (clock w 0).1 (line w) ∧ mass (line w)=(clock w 0).2 :=
  ⟨first w,total _⟩

theorem phases (h : (start w).val%7=0) (d : Nat) :
    ∃ u,Matches (current w (d+1)) (clock w d).1 u ∧
      mass u=(clock w d).2 ∧ (clock w d).1.val%7=0 := by
  induction d with
  | zero => exact ⟨_,(initial w).1,(initial w).2,h⟩
  | succ d ih =>
    obtain ⟨u,b,t,e⟩ := ih
    have v := move b
    have p := endOffset (clock w d).1 u
    have g := aggregate _ e u
    rw [phaseEnd,t] at v p
    rw [t] at g
    rw [show current w (d+1+1)=target.advance (current w (d+1)) from Aligned.more ..]
    exact ⟨_,v,g,p.trans e⟩

theorem second (w : Word) :
    Matches (current w 2) (clock w 1).1 (output (start w) (line w)) := by
  have b := move (initial w).1
  rw [phaseEnd,(initial w).2] at b
  rw [show current w 2=target.advance (current w 1) from Aligned.more ..]
  exact b

theorem cleared (h : (start w).val%7≠0) (d : Nat) :
    Matches (current w (d+3)) (final w) [] := by
  induction d with
  | zero =>
    have g := second w
    have u := move g
    have e : (clock w 1).1.val%7=(start w).val%7 := by
      have z := endOffset (start w) (line w)
      rw [phaseEnd,(initial w).2] at z
      exact z
    have k := erases (clock w 1).1 (output (start w) (line w))
      (by rw [e];exact debris _ h _)
    rw [k.1,phaseEnd,show mass (output (start w) (line w))=
      ((hits (start w) (line w)).map amount).sum from total _] at u
    rw [show current w (0+3)=target.advance (current w 2) from Aligned.more ..]
    exact u
  | succ d ih =>
    rw [show current w (d+1+3)=target.advance (current w (d+3)) from Aligned.more ..]
    exact move ih

theorem phaseCorrect (w : Word) (d : Nat) : phaseAt w d=(current w d).q := by
  cases d with
  | zero => rfl
  | succ d =>
    by_cases e : (start w).val%7=0
    · obtain ⟨_,g,_⟩ := phases e d
      rw [phaseAt,if_pos (.inl e),g.1]
    cases d with
    | zero => rw [phaseAt,if_pos (.inr (by decide)),(initial w).1.1]
    | succ d =>
      cases d with
      | zero => rw [phaseAt,if_pos (.inr (by decide)),(second w).1]
      | succ d => rw [phaseAt,if_neg (by omega)];exact (cleared e d).1.symm

theorem emptyAt {u : List Slot} (h : erase u=[]) (i : Nat) : u[i]?.getD none=none := by
  induction u generalizing i with
  | nil => simp
  | cons x u ih =>
    cases x with
    | none =>
      cases i with
      | zero => rfl
      | succ i => exact ih h i
    | some b =>
      change b::erase u=[] at h
      contradiction

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Climb.Path
