import Rule30.TransitInstructionClock

/-!
The linear part of a two-bit instruction is either identity or a
controlled XOR. Its selector is sensitive to the first program cell
at every odd duration. Thus each rightmost change at a carry ray
changes an actual gate in the instruction two cells to its left.
-/
namespace Rule30.Transit.Instruction
open Ruler

/-- True if changing a changes the output b, with b held fixed. -/
def Op.shear (q : Op) := q.b ^^ q.c

theorem Op.affine (q : Op) (v : Block) :
    q.act v = ⟨v.a ^^ q.a,v.b ^^ q.b ^^ (q.shear && v.a)⟩ := by
  obtain ⟨a,b,c⟩ := q
  obtain ⟨d,e⟩ := v
  cases b <;> cases c <;> cases d <;> simp [act,shear,Bool.xor_assoc]

def Block.diff (u v : Block) : Block := ⟨u.a ^^ v.a,u.b ^^ v.b⟩

theorem Op.linear (q : Op) (u v : Block) :
    (q.act u).diff (q.act v) =
      ⟨(u.diff v).a,(u.diff v).b ^^ (q.shear && (u.diff v).a)⟩ := by
  have lin : ∀ a b c d e f g : Bool,
      ((a ^^ b) ^^ (c ^^ b)) = (a ^^ c) ∧
      ((d ^^ e ^^ (f && a)) ^^ (g ^^ e ^^ (f && c))) =
        (d ^^ g ^^ (f && (a ^^ c))) := by decide
  rw [q.affine,q.affine]
  unfold Block.diff
  exact congr (congrArg Block.mk (lin u.a q.a v.a u.b q.b q.shear v.b).1)
    (lin u.a q.a v.a u.b q.b q.shear v.b).2

theorem Op.extend_shear (q : Op) (y z : Bool) :
    (q.extend y z).shear = (q.shear ^^ !y) := by
  obtain ⟨a,b,c⟩ := q
  cases a <;> cases b <;> cases c <;> cases y <;> rfl

variable {x y : Row} {j : Int}

theorem decode_shear (h : Rightmost x y j) (t : Nat) :
    ((decode x (j-2) t).shear ^^ (decode y (j-2) t).shear) = decide (t%2=1) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [decode,decode,Op.extend_shear,Op.extend_shear,Int.sub_add_cancel]
    have toggle : ∀ a b c d : Bool, c≠d → ((a ^^ !c) ^^ (b ^^ !d)) = !(a ^^ b) := by decide
    rw [toggle _ _ _ _ (Ruler.front h t).1,ih]
    by_cases odd : t%2=1
    · simp [odd,show (t+1)%2≠1 by omega]
    simp [odd,show (t+1)%2=1 by omega]

def flags (x : Row) : Row := fun j => (decode x (j-2) 5).shear

theorem flags.change (h : Rightmost x y j) : Rightmost (flags x) (flags y) j := by
  constructor
  · have eq := decode_shear h 5
    exact (show ∀ a b : Bool, (a ^^ b)=true → a≠b by decide) _ _ eq
  intro i lt
  rw [flags,flags,decode.local (x:=x) (y:=y) (fun k l _ => h.2 k (by omega))]

/-- This is the linear part of the command at the current clock beat. -/
theorem flag (x : Row) (j : Int) (k : Nat) :
    flags (frame x (5*k)) j = (current x (j-2) k).shear := rfl

end Rule30.Transit.Instruction
