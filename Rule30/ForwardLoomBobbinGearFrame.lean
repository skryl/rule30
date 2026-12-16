import Rule30.ForwardLoomBobbinGearData

/-! Four plates form a neutral frame. A pulse renews without
changing the entering phase. Its position within the frame selects
which gate an appended one will feed. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Gear
open HiddenTile.Ivy.Fifo (Word)

def pulse (i : Index) : Word := [Y,X,P,X][i.val]!

def half (i : Index) := plate i ++ plate (i+3)
def trailer (i : Index) := half i ++ plate (i+2)
def band (i : Index) := copies (pulse i) 1029

def lead (i : Index) (a : Bool) := if a then half i else band i
def tail (i : Index) (a : Bool) :=
  if a then half (i+2) ++ band i else half i ++ half (i+2)
def port (i : Index) (a : Bool) := if a then i+2 else i
def slot (i : Index) (gap b : Bool) := if b then pulse i else if gap then O else []

structure Cell where
  a : Bool
  b : Bool
  spare : Bool
deriving DecidableEq, Repr

def standard (a b : Bool) := Cell.mk a b (!b)
def frame (i : Index) (gap : Bool) (c : Cell) :=
  lead i c.a ++ slot (port i c.a) gap c.b ++ tail i c.a ++ slot i gap c.spare

theorem pulseStep (i : Index) :
    Part (phi i) (pulse i) (phi i) (pulse (i+1)) ∧ (pulse i).length=5 := by
  constructor
  · constructor <;> decide +revert
  decide +revert

theorem bandStep (i : Index) :
    Part (phi i) (band i) (phi i) (band (i+1)) := by
  unfold band
  generalize 1029=n
  induction n with
  | zero => exact Part.nil _
  | succ n ih => exact (pulseStep i).1.join ih

theorem slotStep (i : Index) (gap b : Bool) :
    Part (phi i) (slot i gap b) (phi i) (slot (i+1) false b) := by
  cases b
  · cases gap
    · exact Part.nil _
    constructor <;> decide +revert
  exact (pulseStep i).1

theorem halfStep (i : Index) :
    Part (phi i) (half i) (phi (i+2)) (half (i+1)) := by
  have h := (returns i).join (returns (i+3))
  rw [show i+3+3=i+2 by clear h; decide +revert,show i+3+1=i+1+3 by clear h; decide +revert] at h
  exact h

theorem endStep (i : Index) :
    Part (phi i) (trailer i) (phi (i+1)) (trailer (i+1)) := by
  have h := (halfStep i).join (returns (i+2))
  rw [show i+2+3=i+1 by clear h; decide +revert,show i+2+1=i+1+2 by clear h; decide +revert] at h
  exact h

theorem leadStep (i : Index) (a : Bool) :
    Part (phi i) (lead i a) (phi (port i a)) (lead (i+1) a) := by
  cases a
  · exact bandStep i
  exact halfStep i

theorem tailStep (i : Index) (a : Bool) :
    Part (phi (port i a)) (tail i a) (phi i) (tail (i+1) a) := by
  have h := halfStep (i+2)
  rw [show i+2+2=i by clear h; decide +revert,show i+2+1=i+1+2 by clear h; decide +revert] at h
  cases a
  · exact (halfStep i).join h
  exact h.join (bandStep i)

theorem frameStep (i : Index) (gap : Bool) (c : Cell) :
    Part (phi i) (frame i gap c) (phi i) (frame (i+1) false c) := by
  have h := slotStep (port i c.a) gap c.b
  have f : ∀(j : Index) (a : Bool),port j a+1=port (j+1) a := by decide
  rw [f] at h
  exact (((leadStep i c.a).join h).join (tailStep i c.a)).join (slotStep i gap c.spare)

theorem bandSize (i : Index) : (band i).length=5145 := by
  rw [band,copies.length,(pulseStep i).2]

theorem trailerSize (i : Index) :
    (trailer i).length=[7659,7698,7673,7600][i.val]! := by
  rw [trailer,half,List.length_append,List.length_append,sizes,sizes,sizes]
  decide +revert

def size (gap : Bool) (c : Cell) :=
  if gap then 15365 else 15355+5*(c.b.toNat+c.spare.toNat)

theorem supply (a b : Bool) : size false (standard a b)=15360 := by
  cases b <;> rfl

theorem frameSize (i : Index) (gap : Bool) (c : Cell) :
    (frame i gap c).length=size gap c := by
  have e : (half i).length+(half (i+2)).length=10210 := by
    simp only [half,List.length_append,sizes]
    decide +revert
  have f : (lead i c.a).length+(tail i c.a).length=15355 := by
    unfold lead tail
    cases c.a <;> simp only [Bool.false_eq_true,↓reduceIte,List.length_append,bandSize] <;> omega
  have g (j : Index) (b : Bool) :
      (slot j gap b).length=if gap then 5 else 5*b.toNat := by
    cases b <;> cases gap <;> simp only [slot,Bool.false_eq_true,↓reduceIte,(pulseStep j).2] <;> rfl
  simp only [frame,List.length_append,g,size]
  split <;> omega

end Rule30.ForwardLoom.Bobbin.Fifo.Gear
