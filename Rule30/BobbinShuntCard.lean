import Rule30.BobbinShuntRun

/-! Translate commands and their producers to one plate each. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Gear.Shunt
open HiddenTile.Ivy.Fifo (Word line)
open Ring (Pair Bank stage tally)
open Counter (stock stockStep data inc value)
set_option Elab.async false


def low (i : Index) : Nat := [808,754,686,708][i.val]!
def high (i : Index) : Nat := [18533,18534,18501,18463][i.val]!
def site (i : Index) (h : Bool) := if h then high i else low i

def loWriter (i : Index) (c : Pair) : Nat :=
  [867,865,867,865, 768,765,768,765, 747,739,747,739, 777,784,777,784][4*i.val+2*c.1.toNat+c.2.toNat]!
def hiWriter (i : Index) (c : Pair) : Nat :=
  [18572,18577,18577,18550, 18567,18576,18562,18563,
   18504,18588,18515,18539, 18567,18501,18590,18531][4*i.val+2*c.1.toNat+c.2.toNat]!
def writer (i : Index) (c : Pair) (h : Bool) := if h then hiWriter i c else loWriter i c
def kind (i : Index) (c : Pair) (h : Bool) := phi i + phase (writer i c h)
def child (p : Digit) : Nat := [0,2,1,0,2][p.val]!

theorem dates (i : Index) : 0<low i ∧ low i<high i ∧ high i+1<32970 ∧
    phi i+phase (low i)=3 ∧ phi i+phase (high i)=3 := by decide +revert

theorem order (i : Index) (c : Pair) :
    low i<loWriter i c ∧ loWriter i c<high i ∧ high i<hiWriter i c ∧
    hiWriter i c<32970 ∧ kind i c false≠3 ∧ kind i c true≠3 ∧ kind i c true≠4 := by
  rcases c with ⟨a,b⟩
  cases a <;> cases b <;> decide +revert

def base (i : Index) (c : Pair) :=
  if c.1 then lead i false c else center i false c++half i
def baseSize (i : Index) (c : Pair) :=
  if c.1 then leadSize i c else centerSize c+width i+width (i+3)
def last (c : Pair) := c.1 || !c.2
def stem (i : Index) (c : Pair) (h : Bool) :=
  if h then base i c ++ (if last c then plate (i+2) else []) else head i false c
def idx (i : Index) (c : Pair) (h : Bool) :=
  if h then (if last c then i+1 else i+2) else i
def shift (i : Index) (c : Pair) (h : Bool) :=
  if h then baseSize i c + (if last c then width (i+2) else 0) else headSize c

theorem readyBase (i : Index) (c : Pair) :
    Part (phi i) (base i c) (phi (i+2)) (base (i+1) c) := by
  unfold base
  split
  · exact leadStep i false c
  exact (centerStep i false c).join (halfStep i)

theorem ready (i : Index) (c : Pair) (h : Bool) :
    Part (phi i) (stem i c h) (phi (idx i c h)) (stem (i+1) c h) := by
  unfold stem idx
  have q : i+2+3=i+1 := by revert i;decide
  have z : i+2+1=i+1+2 := by clear q;revert i;decide
  split
  · split
    · have a := (readyBase i c).join (returns (i+2))
      rw [q,z] at a
      exact a
    simp only [List.append_nil]
    exact readyBase i c
  exact stockStep i false c.2 2

theorem countBase (i : Index) (c : Pair) : (base i c).length=baseSize i c := by
  unfold base baseSize
  split
  · exact leadLength i c
  rw [List.length_append,centerLength,half,List.length_append,sizes,sizes,Nat.add_assoc]

theorem count (i : Index) (c : Pair) (h : Bool) :
    (stem i c h).length=shift i c h := by
  unfold stem shift
  split
  · rw [List.length_append,countBase]
    split
    · rw [sizes]
    rfl
  exact headLength i c

theorem piece (i : Index) (c : Pair) (h : Bool) :
    ∃y,cell i false c=stem i c h ++ (plate (idx i c h) ++ y) := by
  have q : i+2+3=i+1 := by revert i;decide
  unfold stem idx
  split
  · have e : ∃z,cell i false c=base i c++(plate (i+2)++(plate (i+1)++z)) := by
      unfold base
      split
      · refine ⟨stock i false c.2 433++Ring.drum i++tail i false c,?_⟩
        simp only [cell,center,half,q,List.append_assoc]
      refine ⟨tail i false c,?_⟩
      simp only [cell,Ring.drum,half,q,List.append_assoc]
    obtain ⟨z,eq⟩ := e
    split
    · exact ⟨z,by rw [eq,List.append_assoc]⟩
    exact ⟨plate (i+1)++z,by rw [eq,List.append_nil]⟩
  refine ⟨middle i false c ++ plate (i+3) ++ half (i+2) ++ stock i false c.2 433 ++
    Ring.drum i ++ tail i false c,?_⟩
  simp only [cell,center,lead,List.append_assoc]

def spot (i : Index) (c : Pair) (h : Bool) (d : Nat) (v : Bool) :=
  let s := shift i c h
  let j := idx i c h
  decide (s≤d ∧ d-s<width j) && ((plate j)[d-s]? == some v)

def amount (i : Index) (c : Pair) (h : Bool) (d : Nat) :=
  let j := idx i c h
  shift (i+1) c h + tally (phi j) ((plate j).take (d-shift i c h))


end Rule30.ForwardLoom.Bobbin.Fifo.Gear.Shunt
