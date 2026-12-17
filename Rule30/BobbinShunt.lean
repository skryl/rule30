import Rule30.ForwardLoomBobbinCounter

/-! A two-bit register whose changing phase-three operands control
the positions of two later packets. Each pulse bank depends only
on one of the two input bits. The blank slots disappear on loading. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Gear.Shunt
open HiddenTile.Ivy.Fifo (Word line)
open Ring (Pair Bank stage tally)
open Counter (stock stockStep data inc value)
set_option Elab.async false


def head (i : Index) (g : Bool) (c : Pair) := stock i g c.2 2
def middle (i : Index) (g : Bool) (c : Pair) :=
  stock (i+3) g c.1 2030++stock (i+3) g c.2 45
def lead (i : Index) (g : Bool) (c : Pair) :=
  head i g c++plate i++middle i g c++plate (i+3)
def center (i : Index) (g : Bool) (c : Pair) :=
  lead i g c++half (i+2)++stock i g c.2 433
def tail (i : Index) (g : Bool) (c : Pair) :=
  stock i g (!c.1) 2030++stock i g (!c.2) 480
def cell (i : Index) (g : Bool) (c : Pair) :=
  center i g c++Ring.drum i++tail i g c

def size (g : Bool) := if g then 45520 else 32970
def headSize (c : Pair) := 10*c.2.toNat
def leadSize (i : Index) (c : Pair) :=
  width i+width (i+3)+10150*c.1.toNat+235*c.2.toNat
def centerSize (c : Pair) := 10210+10150*c.1.toNat+2400*c.2.toNat

variable (i : Index) (g : Bool) (c : Pair)

theorem leadStep : Part (phi i) (lead i g c) (phi (i+2)) (lead (i+1) false c) := by
  have e := (((stockStep i g c.2 2).join (returns i)).join
    ((stockStep (i+3) g c.1 2030).join (stockStep (i+3) g c.2 45))).join (returns (i+3))
  rw [show i+3+3=i+2 by clear e;revert i;decide,
    show i+3+1=i+1+3 by clear e;revert i;decide] at e
  exact e

theorem centerStep : Part (phi i) (center i g c) (phi i) (center (i+1) false c) := by
  have e := halfStep (i+2)
  rw [show i+2+2=i by clear e;revert i;decide,show i+2+1=i+1+2 by clear e;revert i;decide] at e
  exact ((leadStep i g c).join e).join (stockStep i g c.2 433)

theorem step : Part (phi i) (cell i g c) (phi i) (cell (i+1) false c) :=
  ((centerStep i g c).join (Ring.drumStep i)).join
    ((stockStep i g (!c.1) 2030).join (stockStep i g (!c.2) 480))

theorem headLength : (head i false c).length=headSize c := by
  rw [head,stock,copies.length,Counter.slotLength,headSize]
  simp;omega

theorem leadLength : (lead i false c).length=leadSize i c := by
  simp only [lead,middle,stock,List.length_append,headLength,headSize,sizes,copies.length,
    Counter.slotLength,leadSize,Bool.false_eq_true,↓reduceIte]
  omega

theorem centerLength : (center i false c).length=centerSize c := by
  simp only [center,List.length_append,leadLength,leadSize,half,sizes,stock,
    copies.length,Counter.slotLength,centerSize,Bool.false_eq_true,↓reduceIte]
  have z := Ring.drumLength i
  simp only [Ring.drum,half,List.length_append,sizes] at z
  omega

theorem cellLength : (cell i g c).length=size g := by
  simp only [cell,center,lead,head,middle,tail,half,stock,List.length_append,sizes,
    Ring.drumLength,copies.length,Counter.slotLength,size]
  have z := Ring.drumLength i
  simp only [Ring.drum,half,List.length_append,sizes] at z
  rcases c with ⟨a,b⟩
  cases g <;> cases a <;> cases b <;> simp <;> omega

theorem individual (a b : Bool) :
    cell 0 true (a,b)=
      ((copies (if b then Y else O) 2++plate 0++
        (copies (if a then X else O) 2030++copies (if b then X else O) 45)++plate 3)++
        half 2++copies (if b then Y else O) 433)++
      Ring.drum 0++(copies (if a then O else Y) 2030++copies (if b then O else Y) 480) := by
  cases a <;> cases b <;> rfl


end Rule30.ForwardLoom.Bobbin.Fifo.Gear.Shunt
