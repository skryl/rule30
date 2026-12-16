import Rule30.ForwardLoomBobbinGearEdit

/-! Independently load two Boolean operands. A true operand puts
pulses after the plates, a false operand before them. Installation
uses fixed-width blank slots, which disappear on the first sweep. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Gear.Ring
set_option Elab.async false
open HiddenTile.Ivy.Fifo (Word line)
abbrev Pair := Bool × Bool

def answer (c : Pair) := !(c.1 || c.2)
def sockets (i : Index) (gap : Bool) (a b : Bool) :=
  copies (slot i gap a) 1094 ++ copies (slot i gap b) 361
def west (i : Index) (gap : Bool) (c : Pair) := sockets i gap (!c.1) (!c.2)
def east (i : Index) (gap : Bool) (c : Pair) := sockets i gap c.1 c.2
def drum (i : Index) := half i ++ half (i+2)
def cell (i : Index) (gap : Bool) (c : Pair) :=
  west i gap c ++ drum i ++ east i gap c

def ahead (c : Pair) := 5470*(!c.1).toNat+1805*(!c.2).toNat
def size (gap : Bool) : Nat := if gap then 24760 else 17485

theorem socketStep (i : Index) (gap a b : Bool) :
    Part (phi i) (sockets i gap a b) (phi i) (sockets (i+1) false a b) := by
  have h (u : Bool) (n : Nat) : Part (phi i) (copies (slot i gap u) n)
      (phi i) (copies (slot (i+1) false u) n) := by
    induction n with
    | zero => exact Part.nil _
    | succ n ih => exact (slotStep _ _ _).join ih
  exact (h a _).join (h b _)

theorem drumStep (i : Index) :
    Part (phi i) (drum i) (phi i) (drum (i+1)) := by
  have a := halfStep (i+2)
  rw [show i+2+2=i by clear a;decide +revert,show i+2+1=i+1+2 by clear a;decide +revert] at a
  exact (halfStep i).join a

theorem changes (i : Index) (gap : Bool) (c : Pair) :
    Part (phi i) (cell i gap c) (phi i) (cell (i+1) false c) :=
  ((socketStep _ _ _ _).join (drumStep i)).join (socketStep _ _ _ _)

theorem socketLength (i : Index) (gap a b : Bool) :
    (sockets i gap a b).length=
      if gap then 7275 else 5470*a.toNat+1805*b.toNat := by
  simp only [sockets,List.length_append,copies.length]
  have h := (pulseStep i).2
  cases gap <;> cases a <;> cases b <;> simp [slot,h,O]

theorem westLength (i : Index) (c : Pair) : (west i false c).length=ahead c := by
  rw [west,socketLength];rfl

theorem drumLength (i : Index) : (drum i).length=10210 := by
  simp only [drum,half,List.length_append,sizes]
  decide +revert

theorem length (i : Index) (gap : Bool) (c : Pair) : (cell i gap c).length=size gap := by
  simp only [cell,List.length_append,drumLength,west,east,socketLength]
  rcases c with ⟨a,b⟩
  cases gap <;> cases a <;> cases b <;> rfl

theorem independent (a b : Bool) :
    cell 0 true (a,b)=
      (copies (if a then O else Y) 1094 ++ copies (if b then O else Y) 361) ++
      drum 0 ++
      (copies (if a then Y else O) 1094 ++ copies (if b then Y else O) 361) := by
  cases a <;> cases b <;> rfl

end Rule30.ForwardLoom.Bobbin.Fifo.Gear.Ring
