import Rule30.ForwardLoomBobbinRingResult

/-! A separate pair of binary inputs per counter. The blank five-bit
slots for the two complementary banks vanish on the first sweep. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Gear.Counter
set_option Elab.async false
open HiddenTile.Ivy.Fifo (Word line)
open Ring (Pair)

def stock (i : Index) (gap b : Bool) (n : Nat) := copies (slot i gap b) n
def head (i : Index) (gap : Bool) (c : Pair) := slot i gap c.2
def middle (i : Index) (gap : Bool) (c : Pair) :=
  slot (i+3) gap (!c.1) ++ stock (i+3) gap c.2 509
def back (i : Index) (gap : Bool) (c : Pair) :=
  slot i gap c.1 ++ stock i gap (!c.2) 510
def lead (i : Index) (gap : Bool) (c : Pair) :=
  head i gap c ++ plate i ++ middle i gap c ++ plate (i+3)
def cell (i : Index) (gap : Bool) (c : Pair) :=
  lead i gap c ++ half (i+2) ++ back i gap c

def size (gap : Bool) := if gap then 15320 else 12765
def leadSize (i : Index) (c : Pair) :=
  width i+width (i+3)+5*(!c.1).toNat+2550*c.2.toNat

theorem stockStep (i : Index) (gap b : Bool) (n : Nat) :
    Part (phi i) (stock i gap b n) (phi i) (stock (i+1) false b n) := by
  induction n with
  | zero => exact Part.nil _
  | succ n ih => exact (slotStep _ _ _).join ih

theorem leadStep (i : Index) (gap : Bool) (c : Pair) :
    Part (phi i) (lead i gap c) (phi (i+2)) (lead (i+1) false c) := by
  have h := (((slotStep i gap c.2).join (returns i)).join
    ((slotStep (i+3) gap (!c.1)).join (stockStep (i+3) gap c.2 509))).join (returns (i+3))
  rw [show i+3+3=i+2 by clear h; decide +revert,
      show i+3+1=i+1+3 by clear h; decide +revert] at h
  exact h

theorem changes (i : Index) (gap : Bool) (c : Pair) :
    Part (phi i) (cell i gap c) (phi i) (cell (i+1) false c) := by
  have h := halfStep (i+2)
  rw [show i+2+2=i by clear h; decide +revert,
      show i+2+1=i+1+2 by clear h; decide +revert] at h
  exact ((leadStep i gap c).join h).join
    ((slotStep i gap c.1).join (stockStep i gap (!c.2) 510))

theorem slotLength (i : Index) (gap b : Bool) :
    (slot i gap b).length=if gap then 5 else 5*b.toNat := by
  cases gap <;> cases b <;> simp only [slot,Bool.false_eq_true,↓reduceIte,(pulseStep i).2] <;> rfl

theorem leadLength (i : Index) (c : Pair) : (lead i false c).length=leadSize i c := by
  simp only [lead,head,middle,stock,List.length_append,copies.length,sizes,slotLength,leadSize,
    Bool.false_eq_true,↓reduceIte]
  omega

theorem cellLength (i : Index) (gap : Bool) (c : Pair) :
    (cell i gap c).length=size gap := by
  simp only [cell,lead,head,middle,back,stock,half,List.length_append,copies.length,sizes,slotLength]
  rcases c with ⟨a,b⟩
  cases gap <;> cases a <;> cases b <;> decide +revert

theorem independent (a b : Bool) :
    cell 0 true (a,b)=
      (if b then Y else O) ++ plate 0 ++
      ((if a then O else X) ++ copies (if b then X else O) 509) ++
      plate 3 ++ half 2 ++
      ((if a then Y else O) ++ copies (if b then O else Y) 510) := by
  cases a <;> cases b <;> rfl

end Rule30.ForwardLoom.Bobbin.Fifo.Gear.Counter
