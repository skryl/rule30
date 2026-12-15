import Rule30.CompassBellCrestPaddedClock

/-!
A static row for the same phase graph as Aligned. Every depth
uses a fresh copy of the original input, followed by enough zeros
to fill one interval. No source configuration is generated here.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Padded
open Pulse (Word)
open Plan (Target)
open Aligned (Fits Before image)

variable (p : Target)

def line (w : Word) (d : Nat) :=
  Aligned.line p w d ++ List.replicate (span p w d-w.length) false

def lines (w : Word) : Nat → Word
  | 0 => []
  | d+1 => lines w d ++ line p w d

def requests (w : Word) := lines p w p.prog.size
def address (w : Word) := image (requests p w) w
def code := Growth.recode Scope.code (address p)

theorem counted (w : Word) (d : Nat) : (lines p w d).length=offset p w d := by
  induction d with
  | zero => rw [lines,origin];rfl
  | succ d ih =>
    have := room p w d
    rw [lines,List.length_append,line,List.length_append,List.length_replicate,
      Aligned.single,ih,more]
    omega

theorem assigned (w : Word) :
    (address p w).length=3*(offset p w p.prog.size+w.length) := by
  rw [address,Aligned.size,requests,counted]

theorem encoded (w : Word) : (code p).row w=Scope.board (address p w) := rfl

theorem budget (w : Word) :
    (code p).left.bits.length=143 ∧ (code p).right.bits.length=2 ∧
    (code p).start w=9 ∧ ((code p).data w).length=
      694+861*(offset p w p.prog.size+w.length) := by
  have e := Scope.budget (address p w)
  rw [assigned] at e
  exact ⟨e.1,e.2.1,e.2.2.1,e.2.2.2.trans (by omega)⟩

theorem admits (w : Word) (d : Nat) :
    true∈lines p w d ↔ true∈Aligned.lines p w d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [lines,Aligned.lines,List.mem_append,List.mem_append,ih]
    simp [line,List.mem_replicate]

theorem before (a : Fits p) (w : Word) (d : Nat) :
    true∉lines p w d ↔ Before p (p.start w) d := by
  exact (not_congr (admits p w d)).trans (Aligned.beforeDepth p a w d)

theorem lead (w : Word) {d k : Nat} (l : d≤k) :
    ∃ v, lines p w k=lines p w d++v := by
  induction k with
  | zero => rw [show d=0 by omega];exact ⟨[],by simp⟩
  | succ k ih =>
    by_cases h : d=k+1
    · rw [h];exact ⟨[],by simp⟩
    obtain ⟨u,e⟩ := ih (by omega)
    exact ⟨u++line p w k,by rw [lines,e,List.append_assoc]⟩

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Padded
