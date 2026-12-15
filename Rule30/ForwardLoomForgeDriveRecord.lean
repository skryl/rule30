import Rule30.ForwardLoomForgeDriveGate

/-! The local readout uses only the bits of the current row. Both
the entry and the new output have an explicit occupancy test. -/
namespace Rule30.ForwardLoom.Forge.Drive

def checkWord (d : Detector) (x : Row) : Bool :=
  decide (∀j : Fin d.pattern.length,x (d.start+j.val)=d.pattern.get j)

theorem confirms (d : Detector) (x : Row) :
    checkWord d x=true ↔ d.fires x := by
  simp [checkWord,Detector.fires]

def collect (new : Bool) (x : Row) (p : Int) : Word :=
  let y := atPort x p
  let f := checkWord alarm y
  if checkWord valid y || f then
    [x (if new then firstSite p f else oldSite p f),x (tip p f)]
  else []

def prior := collect false
def fresh := collect true

theorem nonempty (b : Bool) (x : Row) (p : Int) :
    collect b x p ≠ [] ↔ Active x p := by
  simp only [collect,Active,←confirms]
  split <;> rename_i h <;> simp [Bool.or_eq_true] at h ⊢ <;> simp [h]

variable {w : Word} {i k : Nat} {p : Int} (q : Unmarked w)
    (e : ↑k-p=↑w.length+↑i)

include q e

theorem live_pair (g : w[i]?=some true) :
    let z := run (board w) (period*k+67)
    prior z p=[false,true] ∧ fresh z p=[odd w.length,true] := by
  let z := run (board w) (period*k+67)
  have v : checkWord alarm (atPort z p)=odd w.length := by
    apply Bool.eq_iff_iff.mpr
    rw [confirms,(lights q _ _).2,local_ticket e,g]
    simp
  have u : checkWord valid (atPort z p) || checkWord alarm (atPort z p) := by
    rw [Bool.or_eq_true,confirms,confirms]
    exact (local_active q e).mpr g
  obtain ⟨l,r⟩ := rails q g e
  change prior z p=_ ∧ fresh z p=_
  simp only [prior,fresh,collect,u,if_true,Bool.false_eq_true,if_false]
  rw [v]
  simp [z,l,r,token q g e]

theorem slot_pair (l : i<w.length) :
    let z := run (board w) (period*k+67)
    prior z p=issue false w[i] ∧ fresh z p=issue (odd w.length) w[i] := by
  cases f : w[i]
  · have h : ¬Active (run (board w) (period*k+67)) p := by
      rw [local_active q e,List.getElem?_eq_getElem l,f]
      simp
    have t (b : Bool) := (not_congr (nonempty b _ _)).mpr h
    simp at t
    exact t
  exact live_pair q e ((List.getElem?_eq_getElem l).trans (by rw [f]))

end Rule30.ForwardLoom.Forge.Drive
