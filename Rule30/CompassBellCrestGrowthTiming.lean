import Rule30.CompassBellCrestGrowthCompare

/-!
The observation cadence is fixed by the table and initial word
length. No source steps or mark positions enter its definition.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Growth
open Pulse (Word)
open Queue.Flare.Relay (atStep)

def Before (q : Nat) (w : Word) (j : Nat) := ∀ k<j, ¬(target q).marked (state q w k)
def index (q : Nat) (w : Word) (j : Nat) := 3*offset q w (j/3)+j%3
def time (q : Nat) (w : Word) (j : Nat) := Ribbon.clock (index q w j)

variable {q i j k : Nat} {w : Word}

theorem atOne (q : Nat) (w : Word) (i : Nat) :
    index q w (3*i+1)=3*offset q w i+1 := by
  rw [index,show (3*i+1)/3=i by omega,show (3*i+1)%3=1 by omega]

theorem zero (q : Nat) (w : Word) : index q w 0=0 := by
  simp [index,offZero]

theorem steps (q : Nat) (w : Word) (j : Nat) :
    index q w (j+1)=index q w j+1 ∨ index q w (j+1)=index q w j+1+3*q := by
  unfold index offset
  rcases (show min ((j+1)/3) (w.length/3)=min (j/3) (w.length/3) ∨
      min ((j+1)/3) (w.length/3)=min (j/3) (w.length/3)+1 by omega) with h|h
  · left;rw [h];omega
  right;rw [h,Nat.succ_mul (min (j/3) (w.length/3)) q];omega

theorem increasing (q : Nat) (w : Word) (l : j<k) : index q w j<index q w k := by
  have a : min (j/3) (w.length/3)≤min (k/3) (w.length/3) := by omega
  have d := Nat.mul_le_mul_right q a
  unfold index offset
  omega

theorem strict (q : Nat) (w : Word) (l : j<k) : time q w j<time q w k :=
  Ribbon.strict (increasing q w l)

theorem pace (q : Nat) (w : Word) (j : Nat) :
    time q w j+11≤time q w (j+1) ∧ time q w (j+1)≤time q w j+264+286*q := by
  unfold time Ribbon.clock
  rcases steps q w j with u|u <;> omega

theorem Before.next (e : Before q w j) (h : ¬(target q).marked (state q w j)) :
    Before q w (j+1) := by
  intro k l
  by_cases u : k=j
  · rw [u];exact h
  exact e _ (by omega)

theorem noLater (e : Before q w j) (g : Hit q w k) : j≤k := by
  by_cases l : k<j
  · exact False.elim (e k l g.2)
  omega

theorem liveImage (e : Before q w j) :
    Relay.Before (expand q w) (index q w j) := by
  rcases comparison q w with ⟨_,h⟩|⟨i,h,p⟩
  · exact fun t _ => h t
  have m : index q w j≤3*offset q w i+1 := by
    rw [←atOne]
    rcases Nat.lt_or_eq_of_le (noLater e h) with l|l
    · exact Nat.le_of_lt (increasing q w l)
    exact Nat.le_of_eq (congrArg (index q w) l)
  exact fun t l => (p.1 _ (by omega)).2

theorem sameMark (e : Before q w j) :
    (target q).marked (state q w j) ↔
    Queue.Flare.Relay.target.marked (atStep (expand q w) (index q w j)) := by
  rcases comparison q w with ⟨h,p⟩|⟨i,h,p⟩
  · exact iff_of_false (h _) (p _)
  rcases Nat.lt_or_eq_of_le (noLater e h) with l|l
  · have m := increasing q w l
    rw [atOne] at m
    exact iff_of_false (h.1 _ l).2 (p.1 _ m).2
  rw [l,atOne]
  exact iff_of_true h.2 p.2

theorem phaseAt (e : (state q w j).tape≠[]) : (state q w j).phase.val=j%3 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [nextState,CTS.next] at e ⊢
    cases h : (state q w j).tape with
    | nil => rw [h] at e;exact False.elim (e h)
    | cons b v =>
      specialize ih (by rw [h];intro z;cases z)
      change ((state q w j).phase.val+1)%3=_
      rw [ih];omega

theorem phaseHead (q : Nat) (w : Word) (k : Nat) :
    (target q).marked (state q w (3*k+1)) ↔
    (state q w (3*k+1)).tape.head?.getD false=true := by
  have h : (target q).marked (state q w (3*k+1)) ↔
      (state q w (3*k+1)).tape.head?=some true := by
    refine ⟨And.right,fun g => ⟨?_,g⟩⟩
    apply Fin.ext
    change (state q w _).phase.val=1
    rw [phaseAt (by intro z;rw [z] at g;contradiction)]
    omega
  rw [h]
  cases (state q w (3*k+1)).tape.head? <;> simp

theorem sameHead (e : Before q w (3*k+1)) :
    (state q w (3*k+1)).tape.head?.getD false=
      (atStep (expand q w) (3*offset q w k+1)).tape.head?.getD false := by
  have h := sameMark e
  rw [atOne] at h
  change _ ↔ (target 0).marked (state 0 _ _) at h
  rw [phaseHead,phaseHead] at h
  exact (show ∀ x y : Bool, (x=true ↔ y=true) → x=y by decide) _ _ h

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Growth
