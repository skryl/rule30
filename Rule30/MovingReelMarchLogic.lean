import Rule30.MovingReelMarchEdit

/-!
Four 26-tick programs for the same 13-cell handoff. The high
input has two representations, allowing the initial input to
occupy one independently adjustable site. Each output returns
to the canonical representation.
-/
namespace Rule30.MovingReel.March.Logic
open Center (driven)
open Center.Reverse (word)
open Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback (extend)

inductive Op where
  | copy
  | invert
  | clear
  | set
  deriving DecidableEq, Repr

def Op.eval : Op → Bool → Bool
  | .copy,b => b
  | .invert,b => !b
  | .clear,_ => false
  | .set,_ => true

def Op.left : Op → Nat
  | .copy => 0x3563e54
  | .invert => 0x3573e54
  | .clear => 0x3563e74
  | .set => 0x3d63e54

def Op.low : Op → Nat
  | .copy => 0x800023
  | .invert => 0x800023
  | .clear => 0x898002
  | .set => 0x90123

def Op.arm : Op → Nat
  | .copy => 0x87
  | .invert => 0x87
  | .clear => 0x86
  | .set => 0x8f

theorem complete (f : Bool → Bool) : ∃c : Op,∀b,c.eval b=f b := by
  cases x : f false <;> cases y : f true
  · exact ⟨.clear,by intro b;cases b <;> simp [Op.eval,x,y]⟩
  · exact ⟨.copy,by intro b;cases b <;> simp [Op.eval,x,y]⟩
  · exact ⟨.invert,by intro b;cases b <;> simp [Op.eval,x,y]⟩
  exact ⟨.set,by intro b;cases b <;> simp [Op.eval,x,y]⟩

inductive Form where
  | low
  | high
  | raised
  deriving DecidableEq, Repr

def Form.bits : Form → Nat
  | .low => 82
  | .high => 74
  | .raised => 90

def Form.bit : Form → Bool
  | .low => false
  | _ => true

def Form.normal (b : Bool) := if b then high else low

theorem Form.canonical (b : Bool) :
    (normal b).bit=b ∧ (normal b).bits=output b := by cases b <;> exact ⟨rfl,rfl⟩

def advance (c : Op) (i w : Nat) :=
  [driven w (c.left.testBit i)%2^20,
   driven (w+2^20) (c.left.testBit i)%2^20]

def chart (c : Op) (r : Form) : Nat → List Nat
  | 0 => [c.arm+2^13*r.bits]
  | i+1 => ((chart c r i).flatMap (advance c i)).eraseDups

set_option maxRecDepth 12000
set_option maxHeartbeats 6000000

private theorem valid (c : Op) (r : Form) (i : Fin 27) :
    ∀w∈chart c r i.val,
      (i.val<26 → c.left.testBit i.val=true ∨ w.testBit 0=c.low.testBit i.val) ∧
      (i.val=26 → w%128=output (c.eval r.bit)) := by
  cases c <;> cases r <;> decide +revert +kernel

def Path (z : Row) (c : Op) (r : Form) (i : Nat) := word z (-13) 20∈chart c r i

variable {z : Row} {c : Op} {r : Form} {i : Nat}

theorem initial (a : word z (-13) 13=c.arm) (b : word z 0 7=r.bits) : Path z c r 0 := by
  rw [Path,chart,List.mem_singleton,show 20=13+7 by decide,joined,a,
    show (-13:Int)+↑(13:Nat)=0 by decide,b]

theorem Path.boundary (a : Path z c r i) (l : i<26) :
    c.left.testBit i=true ∨ z (-13)=c.low.testBit i := by
  have h := (valid c r ⟨i,by omega⟩ _ a).1 l
  dsimp only at h
  rw [Center.word_bit _ _ (by decide),Int.natCast_zero,Int.add_zero] at h
  exact h

theorem Path.next (a : Path z c r i) (e : z (-14)=c.left.testBit i) :
    Path (step z) c r (i+1) := by
  rw [Path,chart,show (-13:Int)= -14+1 by decide,Center.Masks.word_next,e]
  apply dedup _ _ [] (.inl _)
  apply List.mem_flatMap.mpr
  refine ⟨_,a,?_⟩
  rw [show (-14:Int)+1= -13 by decide]
  rcases extend z (-13) 20 with h|h <;> simp only [h,advance,List.mem_cons] <;> simp

theorem Path.finish (a : Path z c r 26) : word z (-13) 7=output (c.eval r.bit) := by
  have h := (valid c r ⟨26,by decide⟩ _ a).2 rfl
  rw [show 128=2^7 by decide,cropped _ _ _ _ (by decide)] at h
  exact h

end Rule30.MovingReel.March.Logic
