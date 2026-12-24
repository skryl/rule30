import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteClock

/-! A complete binary decision tree. Every branch stores two literals.
A completed subtree costs the same number of periods for every data assignment. -/
namespace Rule30.LampStop.Carrier29.Rim.Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Branching
set_option Elab.async false

/-- The branch condition uses a live first result and the second literal. -/
def gate (a b : Bool) := !a && b

inductive Tree : Nat → Type where
  | leaf : Bool → Tree 0
  | fork {d : Nat} : Bool → Bool → Tree d → Tree d → Tree (d+1)

variable {d : Nat}

def result : {d : Nat} → Tree d → Bool
  | _,.leaf v => v
  | _,.fork a b l h => if gate a b then result h else result l

/-- The final two charges close the account without loading a gate output. -/
theorem balance (a b : Bool) (r : Nat) :
    r*(gate a b).toNat + r*(gate a (!b)).toNat + r*(gate (!a) true).toNat = r := by
  cases a <;> cases b <;> simp [gate]

/-- Additional quiet panel that restores the spatial phase. -/
def trim (r : Nat) := (9+29-3*r%29)%29

theorem aligned (r : Nat) : (3*drift r+drift (trim r))%29=0 := by
  have e := (cycleWidth r).1
  have h := (cycleWidth (trim r)).1
  rw [quietCost] at e h
  unfold width boot at e h
  rw [padCount] at e h
  unfold trim at *
  omega

structure Span where
  cost : Nat
  units : Nat

def Span.rays (c : Span) := 29*(c.cost+c.units)

def grow (c : Span) : Span :=
  let r := c.units
  ⟨3*fee r+2*c.cost+fee (trim r)+r,
    (3*drift r+drift (trim r))/29+r⟩

def span : Nat → Span
  | 0 => ⟨183,75⟩
  | j+1 => grow (span j)

/-- The number of 29-tick charges needed to skip this whole child. -/
def weight (d : Nat) := (span d).units

theorem stepWidth (d : Nat) :
    (span (d+1)).rays = 3*width (weight d)+2*(span d).rays+width (trim (weight d)) := by
  rw [span,grow,Span.rays,Span.rays]
  have a := aligned (weight d)
  have e := (cycleWidth (weight d)).1
  have h := (cycleWidth (trim (weight d))).1
  unfold weight at *
  dsimp only
  omega

theorem stepCost (d : Nat) :
    (span (d+1)).cost = 3*fee (weight d)+2*(span d).cost+fee (trim (weight d))+weight d := rfl

theorem enough (d : Nat) : 75≤weight d := by
  induction d with
  | zero => decide
  | succ d ih =>
    change 75≤(3*drift (weight d)+drift (trim (weight d)))/29+weight d
    omega

/-- The displacement of the selected reply, the same along all paths. -/
def offset : Nat → Nat
  | 0 => 0
  | d+1 => drift (weight d)+offset d

/-- The elapsed time does depend on the path. -/
def wait : {d : Nat} → Tree d → Nat
  | _,.leaf _ => 0
  | d+1,.fork a b l h =>
    boot (weight d) + if gate a b then (span d).rays+wait h else wait l

theorem room (p : Tree d) : offset d+wait p+7482≤(span d).rays := by
  induction p with
  | leaf => exact Nat.le_refl _
  | @fork d a b l h hl hh =>
    rw [stepWidth,offset,wait]
    have e := (cycleWidth (weight d)).1
    rw [quietCost] at e
    split <;> omega

/-- No two leaves of a fixed depth share a nominal date on different paths. -/
def index : {d : Nat} → Tree d → Nat
  | _,.leaf _ => 0
  | d+1,.fork a b l h => if gate a b then 2^d+index h else index l

theorem indexBound (z : Tree d) : index z<2^d := by
  induction z with
  | leaf => simp [index]
  | fork _ _ _ _ a b =>
    rw [index,Nat.pow_succ]
    split <;> omega

theorem dateOrder (p q : Tree d) : wait p<wait q ↔ index p<index q := by
  induction p with
  | leaf => cases q; simp [wait,index]
  | @fork d a b l h hl hh =>
    cases q with
    | fork u v s t =>
      have w := room l
      have y := room s
      have i := indexBound l
      have j := indexBound s
      simp only [wait,index]
      cases gate a b <;> cases gate u v <;> simp only [Bool.false_eq_true,if_false,if_true]
      · simpa using hl s
      · omega
      · omega
      · simpa using hh t

end Rule30.LampStop.Carrier29.Rim.Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Branching
