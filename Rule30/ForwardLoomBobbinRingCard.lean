import Rule30.ForwardLoomBobbinRingFrame

/-! Positions in each renewed cell, counted in binary commands.
At every port the last high in the common writer's appendant
is the child being tracked. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Gear.Ring
set_option Elab.async false
open HiddenTile.Ivy.Fifo (Word line)

def port (i : Index) : Nat := [7943,7964,7931,7903][i.val]!
def writer (i : Index) : Nat := [8075,8005,7947,7910][i.val]!
def kind (i : Index) : Digit := [0,4,4,0][i.val]!
def child (i : Index) : Nat := [0,3,3,0][i.val]!

def cursor (i : Index) (c : Pair) :=
  let f : Index → List Nat := fun j =>
    [[7964,8016,8063,8063],[7928,7967,7955,7949],
     [7900,7957,7837,7874],[7943,7974,7999,7921]][j.val]!
  (f i)[2*c.1.toNat+c.2.toNat]!

def due (i : Index) (c : Pair) := cursor i c+child i
def destination (i : Index) (c : Pair) : Digit := phi (i+1)+phase (due i c)

theorem dates (i : Index) :
    port i<writer i ∧ writer i<17485 ∧
    phi i+phase (port i)=3 ∧ phi i+phase (writer i)=kind i ∧
    (birth (kind i))[child i]?=some true ∧
    (birth (kind i))[child i+1]?=some false := by decide +revert +kernel

theorem next (i : Index) (c : Pair) :
    (due i c=port (i+1) ↔ answer c=true) ∧
    (destination i c=3 ↔ answer c=true) := by
  rcases c with ⟨a,b⟩
  cases a <;> cases b <;> decide +revert +kernel

def first (i : Index) (c : Pair) :=
  if c.1 then (if c.2 then trailer i else half i) else ([] : Word)
def index (i : Index) (c : Pair) :=
  if c.1 then (if c.2 then i+1 else i+2) else i
def front (i : Index) (c : Pair) := west i false c ++ first i c
def shift (i : Index) (c : Pair) := ahead c +
  (if c.1 then width i + width (i+3) + (if c.2 then width (i+2) else 0) else 0)

theorem ready (i : Index) (c : Pair) :
    Part (phi i) (front i c) (phi (index i c)) (front (i+1) c) := by
  have e : Part (phi i) (first i c) (phi (index i c)) (first (i+1) c) := by
    unfold first index
    split
    · split
      · exact endStep i
      exact halfStep i
    exact Part.nil _
  exact (socketStep _ _ _ _).join e

theorem count (i : Index) (c : Pair) : (front i c).length=shift i c := by
  rw [front,List.length_append,westLength]
  simp only [first,shift,trailer,half]
  (repeat' split) <;> simp only [List.length_append,sizes,List.length_nil,Nat.add_zero]

theorem piece (i : Index) (c : Pair) :
    ∃y,cell i false c=front i c ++ (plate (index i c) ++ y) := by
  unfold cell front first index drum trailer
  split
  · split
    · refine ⟨east i false c,?_⟩
      rw [show half (i+2)=plate (i+2)++plate (i+1) by
        rw [half,show i+2+3=i+1 from (by decide +kernel : ∀ j : Index,j+2+3=j+1) i]]
      simp only [List.append_assoc]
    refine ⟨plate (i+2+3)++east i false c,?_⟩
    simp only [half,List.append_assoc]
  refine ⟨plate (i+3)++half (i+2)++east i false c,?_⟩
  simp only [half,List.append_nil,List.append_assoc]

def target (i : Index) (c : Pair) := plate (index i c)
def tally (p : Digit) (u : Word) := (children (scan p u).ones).length

def card (i : Index) (c : Pair) :=
  decide (shift i c≤port i ∧ writer i-shift i c<width (index i c)) &&
  ((target i c)[port i-shift i c]? == some (answer c)) &&
  ((target i c)[writer i-shift i c]? == some true) &&
  (shift (i+1) c+tally (phi (index i c)) ((target i c).take (writer i-shift i c)) == cursor i c)

end Rule30.ForwardLoom.Bobbin.Fifo.Gear.Ring
