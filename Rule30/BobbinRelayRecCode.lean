import Rule30.BobbinRelayRecJoint
import Rule30.BobbinRelayShadowRecord

/-!
One scan executes a finite block of Boolean instructions and hands its
computed value to the next block. Each instruction operand occupies
one literal site of the block before it is packed into the stock.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rec
open RingScan Carry Shadow.Control
set_option Elab.async false

abbrev Op := Shadow.Record.Op
abbrev Command := Op × Bool
abbrev Block := List Command

def mask : Op → Nat
  | .both => 0x68
  | .nand => 0x08
  | .either => 0
  | .nor => 0x30
  | .xor => 0x1b
  | .xnor => 0x03

def word (c : Command) : Tape := fun i => (mask c.1+4*c.2.toNat).testBit i

def act (c : Command) (q : Bool) := Shadow.Record.act c.1 q c.2

theorem literal (c : Command) (i : Fin 8) :
    word c i.val = if i.val=2 then c.2 else (mask c.1).testBit i.val := by
  rcases c with ⟨o,b⟩
  cases o <;> decide +revert +kernel

theorem command (c : Command) (q : Bool) :
    carry (key q) (word c) 8=key (act c q) := by
  rcases c with ⟨o,b⟩
  cases o <;> decide +revert +kernel

def compute : Block → Bool → Bool
  | [],q => q
  | c::cs,q => compute cs (act c q)

def length (w : Block) := 8*w.length

def encode : Block → Tape → Tape
  | [],s => s
  | c::cs,s => concat (word c) 8 (encode cs s)

def stage (w : Block) (s : Tape) := encode w (joint s)
def span (w : Block) := length w+17
def contact (n : Nat) (w : Block) := n+length w+9

theorem cost (w : Block) : 17≤span w := by unfold span;omega

variable {x s : Tape} {n : Nat} {q : Bool} {c : Command} {w : Block}

theorem one (h : Entry x n q (concat (word c) 8 s)) :
    Entry x (n+8) (act c q) s := by
  constructor
  · rw [along,h.signal,h.stock]
    exact (matched (m:=8) (fun _ hi => if_pos hi) _ _ (Nat.le_refl _)).trans (command c q)
  rw [split,h.stock,tail]

theorem block (h : Entry x n q (encode w s)) :
    Entry x (n+length w) (compute w q) s := by
  induction w generalizing n q with
  | nil => exact h
  | cons c w ih =>
    have e : n+length (c::w) = n+8+length w := by simp [length]; omega
    rw [e]
    exact ih (one h)

theorem output (h : Entry x n q (stage w s)) :
    scan x (contact n w)=compute w q := read (block h)

theorem forward (h : Entry x n q (stage w s)) :
    Entry (scan x) (n+span w) (compute w q) s := by
  rw [span,← Nat.add_assoc]
  exact advance (block h)

theorem replaceOutput (h : Entry x n q (stage w s)) (v : Bool) :
    Entry (replace (scan x) (contact n w) v) (n+span w) v s := by
  rw [span,← Nat.add_assoc]
  exact switch (block h) v

theorem upper (w : Block) (s : Tape) :
    drop (stage w s) (span w) = push s := by
  induction w with
  | nil => exact tail _ _ _
  | cons c w ih =>
    have e : span (c::w)=8+span w := by simp [span,length];omega
    rw [e,split,stage,encode,tail]
    exact ih

theorem lower (w : Block) (s t : Tape) {i : Nat} (lt : i<span w) :
    stage w s i=stage w t i := by
  induction w generalizing i with
  | nil =>
    change i<17 at lt
    simp only [stage,encode,joint,concat,if_pos lt]
  | cons c w ih =>
    have e : span (c::w)=8+span w := by simp [span,length];omega
    rw [e] at lt
    rw [stage,stage,encode,encode,concat,concat]
    split
    · rfl
    exact ih (by omega)

end Rule30.ForwardLoom.Bobbin.Relay.Rec
