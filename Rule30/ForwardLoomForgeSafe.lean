import Rule30.ForwardLoomForgeMark

/-! With even length and ones only in phase one, each new 01
again ends in phase one. Every nonempty negative example containing
a one keeps computing. -/
namespace Rule30.ForwardLoom.Forge

def Safe (k : Nat) (w : Word) :=
  ∀ i : Nat,w[i]?=some true → (k+i)%2=1 ∧ (k+w.length)%2=0

variable {k i : Nat} {w : Word} {b : Bool}

theorem Safe.next (h : Safe k (b::w)) : Safe (k+1) (w++issue (slot k) b) := by
  intro j q
  have l : (issue (slot k) b).length%2=0 := by cases b <;> simp [issue]
  rw [List.length_append]
  by_cases u : j<w.length
  · rw [List.getElem?_append_left u] at q
    have v := h (j+1) (by simpa)
    rw [List.length_cons] at v
    omega
  rw [List.getElem?_append_right (by omega)] at q
  cases b
  · simp [issue] at q
  have e := h 0 rfl
  rw [List.length_cons] at e
  have z : k%2=1 := by omega
  have r : j-w.length=1 := by
    have y := List.getElem?_eq_some_iff.mp q
    have a : j-w.length<2 := y.choose
    rcases (show j-w.length=0 ∨ j-w.length=1 by omega) with d|d
    · simp [issue,d,slot,z] at q
    exact d
  omega

theorem Safe.still (h : Safe k w) (n : Nat) :
    ¬marked (iterateSource CTS.next (stage k w) n) := by
  induction n generalizing k w with
  | zero =>
    rw [iterateSource]
    cases w with
    | nil => simp [marked,emitted,stage]
    | cons b w =>
      rw [marked,emittedAt]
      cases b
      · simp [issue]
      have e := h 0 rfl
      simp [issue,slot,show k%2=1 by omega]
  | succ n ih =>
    rw [iterateSource]
    cases w with
    | nil => exact ih h
    | cons b w =>
      rw [command]
      exact ih h.next

theorem criterion (w : Word) :
    Halts CTS.next marked (start w) ↔ ∃i,Target w i := by
  constructor
  · rintro ⟨n,q⟩
    apply Classical.byContradiction
    intro e
    have h : Safe 0 w := by
      intro i u
      have z : ¬(i%2=0 ∨ w.length%2=1) := fun r => e ⟨i,u,r⟩
      omega
    exact h.still n q
  rintro ⟨i,h⟩
  exact hits h

theorem keep (h : true∈w) (k n : Nat) :
    true∈(iterateSource CTS.next (stage k w) n).tape := by
  induction n generalizing k w with
  | zero => exact h
  | succ n ih =>
    cases w with
    | nil => contradiction
    | cons b w =>
      rw [iterateSource,command]
      apply ih
      cases b
      · simpa [issue] using h
      simp [issue]

theorem live (h : true∈w) : ¬Halts CTS.next CTS.halted (start w) := by
  rintro ⟨n,e⟩
  have q : true∈(iterateSource CTS.next (start w) n).tape := keep h 0 n
  rw [show (iterateSource CTS.next (start w) n).tape=[] from e] at q
  contradiction

end Rule30.ForwardLoom.Forge
