import Rule30.ForwardLoomBobbinCounterRun

/-! The two commands both have phase two. These cuts keep the kernel
computation within one plate, even for a large array. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Gear.Counter
set_option Elab.async false
open HiddenTile.Ivy.Fifo (Word)
open Ring (Pair tally)

def low (i : Index) : Nat := [277,308,290,252][i.val]!
def high (i : Index) : Nat := [8377,8378,8340,8327][i.val]!
def inc (c : Pair) : Pair := (Bool.xor c.1 c.2,!c.2)
def data (i : Index) (c : Pair) : Pair := [inc (inc (inc c)),c,inc c,inc (inc c)][i.val]!

theorem dates (i : Index) :
    10≤low i ∧ low i+20≤high i ∧ high i+10<12765 ∧
    phi i+phase (low i)=2 ∧ phi i+phase (high i)=2 := by decide +revert

theorem increment (i : Index) (c : Pair) : data (i+1) c=inc (data i c) := by
  rcases c with ⟨a,b⟩
  cases a <;> cases b <;> decide +revert

theorem modulo (c : Pair) :
    2*(inc c).1.toNat+(inc c).2.toNat=(2*c.1.toNat+c.2.toNat+1)%4 := by
  rcases c with ⟨a,b⟩
  cases a <;> cases b <;> rfl

-- false selects the low bit, true the high bit.
def stem (i : Index) (c : Pair) (h : Bool) :=
  if h then lead i false c ++ (if c.2 then [] else plate (i+2)) else head i false c
def idx (i : Index) (c : Pair) (h : Bool) :=
  if h then (if c.2 then i+2 else i+1) else i
def shift (i : Index) (c : Pair) (h : Bool) :=
  if h then leadSize i c + (if c.2 then 0 else width (i+2)) else 5*c.2.toNat

theorem ready (i : Index) (c : Pair) (h : Bool) :
    Part (phi i) (stem i c h) (phi (idx i c h)) (stem (i+1) c h) := by
  unfold stem idx
  split
  · split
    · simp only [List.append_nil]
      exact leadStep i false c
    have a := (leadStep i false c).join (returns (i+2))
    rw [show i+2+3=i+1 by clear a; decide +revert,
        show i+2+1=i+1+2 by clear a; decide +revert] at a
    exact a
  exact slotStep i false c.2

theorem count (i : Index) (c : Pair) (h : Bool) :
    (stem i c h).length=shift i c h := by
  unfold stem shift
  split
  · rw [List.length_append,leadLength]
    split
    · rfl
    rw [sizes]
  rw [head,slotLength]
  rfl

theorem piece (i : Index) (c : Pair) (h : Bool) :
    ∃y,cell i false c=stem i c h ++ (plate (idx i c h) ++ y) := by
  unfold cell stem idx
  split
  · rw [half,show i+2+3=i+1 by decide +revert]
    split
    · exact ⟨plate (i+1) ++ back i false c,by simp only [List.append_nil,List.append_assoc]⟩
    exact ⟨back i false c,by simp only [List.append_assoc]⟩
  refine ⟨middle i false c ++ plate (i+3) ++ half (i+2) ++ back i false c,?_⟩
  simp only [lead,List.append_assoc]

def spot (i : Index) (c : Pair) (h : Bool) (d : Nat) (v : Bool) :=
  let s := shift i c h
  let j := idx i c h
  decide (s≤d ∧ d-s<width j) && ((plate j)[d-s]? == some v)

def amount (i : Index) (c : Pair) (h : Bool) (d : Nat) :=
  let j := idx i c h
  shift (i+1) c h + tally (phi j) ((plate j).take (d-shift i c h))

def lowPos (i : Index) (c : Pair) (v : Bool) :=
  low (i+1)+5*(data i c).2.toNat-5*v.toNat

def highPos (i : Index) (c : Pair) (u v : Bool) :=
  high (i+1)+5*(data i c).2.toNat+5*(data i c).1.toNat-5*v.toNat-5*u.toNat

end Rule30.ForwardLoom.Bobbin.Fifo.Gear.Counter
