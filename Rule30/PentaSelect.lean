import Rule30.PentaMaps

/-! The ten selector words are independent of the program. Every
intermediate command avoids residue four. Only the last output of
each selected slot may itself be four. -/
namespace Rule30.Penta

def signal (b : Bool) : Tape := if b then [2,0,3,0] else [0,0,0,0]

def slot : Bool → Digit → Tape
  | false, 0 => [3,3,3,0,0,1,1,3,0,0,1,1,3,1,0,1,3,0,0,0,1,1,3,0,0,0,1]
  | false, 1 => [3,3,3,0,0,1,0,0,1,3,0,0,1,0,1,3,0,1,1,3,0,1,0,0,1,3,1,1,3,0,0,0,1]
  | false, 2 => [3,3,3,0,0,1,0,0,3,0,1,0,0,0,1,0,1,3,0,1,3,0,0,1,0,1,1,3,0,0,0,1]
  | false, 3 => [3,3,3,0,0,1,0,0,1,3,0,1,3,0,1,0,1,0,3,0,0,1,0,0,0,1,1,3,0,0,0,1]
  | false, 4 => [3,3,3,0,0,1,0,0,3,0,1,0,0,1,0,3,1,0,0,0,1,0,3,0,1,1,1,3,0,0,0,1]
  | true, 0 => [3,3,3,0,0,1,0,0,1,3,0,0,1,1,3,0,1,0,0,3,1,1,3,1,3,3,0,3,1,0,0,1,3,0,1,0,0,1,1,3,1,1,3,0,0,0,1]
  | true, 1 => [3,3,3,0,0,1,0,0,3,1,3,3,0,0,3,0,1,1,3,0,1,0,0,1,0,0,3,1,1,3,0,1,1,0,0,3,0,1,0,0,0,1,0,1,3,0,1]
  | true, 2 => [3,3,3,0,0,1,0,0,3,1,3,3,0,3,0,1,0,0,0,1,0,0,0,0,3,0,0,1,1,0,3,0,1,1,3,0,1,0,0,0,1,0,1,3,0,1]
  | true, 3 => [3,3,3,0,0,1,0,0,1,3,0,0,0,1,0,0,3,1,1,0,3,0,1,1,3,0,1,0,0,1,3,1,1,3,0,1,1,0,0,3,0,1,0,0,0,1,0,1,3,0,1]
  | true, 4 => [3,3,3,0,0,1,0,0,3,0,1,1,0,0,0,3,1,0,0,1,3,0,0,1,1,0,3,0,1,1,0,0,3,0,1,0,0,0,1,0,1,3,0,1]

theorem slotRun (P : Tape) (b q : Bool) (r : Digit) :
    Maps P (signal q) (signal q) (slot b r) (if q=b then [r] else []) := by
  apply checked
  have h : ∀r : Digit,r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 := by decide
  rcases h r with rfl|rfl|rfl|rfl|rfl <;> cases q <;> cases b <;> decide +kernel

theorem slots (P : Tape) (b q : Bool) (w : Tape) :
    Maps P (signal q) (signal q) (w.flatMap (slot b)) (if q=b then w else []) := by
  induction w with
  | nil =>
    have h := Maps.blank P (signal q)
    simpa only [ite_self] using h
  | cons r w ih =>
    have g := (slotRun P b q r).join ih
    rw [List.flatMap_cons]
    split <;> rename_i e
    · rw [if_pos e,if_pos e] at g;exact g
    rw [if_neg e,if_neg e] at g;exact g

def choose (u v : Tape) := u.flatMap (slot false)++v.flatMap (slot true)

theorem select (P : Tape) (q : Bool) (u v : Tape) :
    Maps P (signal q) (signal q) (choose u v) (if q then v else u) := by
  have h := (slots P false q u).join (slots P true q v)
  cases q
  · simpa only [choose,↓reduceIte,Bool.false_eq_true,List.append_nil] using h
  exact h

def path (bits : List Bool) := bits.flatMap signal

def tree : Nat → (List Bool → Tape) → Tape
  | 0,f => f []
  | n+1,f =>
    choose (tree n fun v=>f (false::v)) (tree n fun v=>f (true::v))

theorem branch (P : Tape) (bits : List Bool) (f : List Bool → Tape) :
    Maps P (path bits) (path bits) (tree bits.length f) (f bits) := by
  induction bits generalizing f with
  | nil => exact ⟨rfl,rfl⟩
  | cons q v ih =>
    let g (b : Bool) := tree v.length fun w=>f (b::w)
    have h : Maps P (signal q) (signal q) (choose (g false) (g true)) (g q) := by
      have e := select P q (g false) (g true)
      cases q <;> exact e
    exact h.follow (ih fun w=>f (q::w))

end Rule30.Penta
