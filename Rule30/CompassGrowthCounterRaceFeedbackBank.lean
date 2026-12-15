import Rule30.CompassGrowthCounterRaceFeedbackStrip

/-!
The 11 steps of the joint contact. Each mask indexes the word at
6..14. Each transition covers both possible new bits above it.
When site 5 is low, site 6 agrees with the arriving probe alone.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback
open Center.Masks (pre pre_step zeroes zeroes_bit)
open Center.Reverse (word short)

def bank (b : Bool) : Nat → Nat
  | 0 => limit 6
  | 1 => if b then
    0x4000400040000000000040004000000040004000000000000000400040000000400040004000000000004000000000000000400000000000000040004000000
    else 0x4000400040000000000040004000000040004000000000000000400040000000400040004000000000004000000000000000400000000000000040004000000
  | 2 => if b then
    0x800000000000000080000000000000008000000080000000800000008000000080000000000000008000000000000000800000008000000080000000800
    else 0x400000000000000040000000000000004000000040000000400000004000000040000000000000004000000000000000400000004000000040000000400
  | 3 => if b then
    0x1000100000000000000010001000000010001000000000000000100010000000100000000000000000001000000000000000100000000000000010001000000
    else 0x4000400000000000000040004000000040004000000000000000400040000000400000000000000000004000000000000000400000000000000040004000000
  | 4 => if b then
    0x2000000000000000200000000000000020000000000000002000000020000000200000000000000020000000000000002000000000000000200000002000
    else 0x400000000000000040000000000000004000000000000000400000004000000040000000000000004000000000000000400000000000000040000000400
  | 5 => if b then
    0x10000000000000001000100000000000100000000000000010001000000000000000000000000000100000000000000010000000000000001000100000
    else 0x400000000000000040004000000000004000000000000000400040000000000000000000000000004000000000000000400000000000000040004000000
  | 6 => if b then
    0x40000000000000004040000000000000400000000000000040400000000000000040000000000000400000000000000040000000000000004040000000000000
    else 0x400000000000000040000000000000004000000000000000400000000000000040000000000000004000000000000000400000000000000040000000000
  | 7 => if b then
    0x800080000000000000008000000000008000800000000000800080000000000000000000000000008000800000000000800080000000000080008
    else 0x400000000000000040000000000000004000000000000000400000000000000000000000000000004000000000000000400000000000000040000000000
  | 8 => if b then
    0x10000010100000101000000000000010000000101000000010000000000000101000001010000010000000000000000000000010100000001000000000000010
    else 0x400000000000000040000000000000004000000000000000400000000000000000000000000000004000000000000000400000000000000040000000000
  | 9 => if b then
    0x808000000000008000000080000000008080000000000080800000000000008080800000000000008000008000000000808000000000008080
    else 0x400000000000000040000000000000004000000000000000400000000000000000000000000000004000000000000000400000000000000040000000000
  | 10 => if b then
    0x100000001010000000100010101000101000000000100000001000101000000010000010100000000010000000100010100000000010000000000010100
    else 0x400000000000000040000000000000004000000000000000400000000000000000000000000000004000000000000000400000000000000040000000000
  | _ => if b then
    0x20002000000020202200022000000200000020200000002002000220000000200000220000002000220000200000020000002020000000200200020000000
    else 0x400000000000000040000000000000004000000000000000400000000000000000000000000000004000000000000000400000000000000040000000000

def drive (b : Bool) (k : Nat) := cell b (11-k) (3+k)
def firstBit (b : Bool) (k : Nat) := cell b (11-k) (2+k)
abbrev Check (b : Bool) (k : Nat) :=
  bank b k &&& pre 9 (drive b k) (bank b (k+1))=bank b k ∧
    (drive b k=true ∨ (firstBit b k=false ∧ bank b k &&& zeroes 9 0=bank b k))

private theorem case0 (b : Bool) : Check b 0 := by cases b <;> decide +kernel
private theorem case1 (b : Bool) : Check b 1 := by cases b <;> decide +kernel
private theorem case2 (b : Bool) : Check b 2 := by cases b <;> decide +kernel
private theorem case3 (b : Bool) : Check b 3 := by cases b <;> decide +kernel
private theorem case4 (b : Bool) : Check b 4 := by cases b <;> decide +kernel
private theorem case5 (b : Bool) : Check b 5 := by cases b <;> decide +kernel
private theorem case6 (b : Bool) : Check b 6 := by cases b <;> decide +kernel
private theorem case7 (b : Bool) : Check b 7 := by cases b <;> decide +kernel
private theorem case8 (b : Bool) : Check b 8 := by cases b <;> decide +kernel
private theorem case9 (b : Bool) : Check b 9 := by cases b <;> decide +kernel
private theorem case10 (b : Bool) : Check b 10 := by cases b <;> decide +kernel

theorem checked (b : Bool) {k : Nat} (a : k<11) : Check b k := by
  rcases (show k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 by omega) with
    e|e|e|e|e|e|e|e|e|e|e
  · rw [e];exact case0 b
  · rw [e];exact case1 b
  · rw [e];exact case2 b
  · rw [e];exact case3 b
  · rw [e];exact case4 b
  · rw [e];exact case5 b
  · rw [e];exact case6 b
  · rw [e];exact case7 b
  · rw [e];exact case8 b
  · rw [e];exact case9 b
  · rw [e];exact case10 b

theorem andRight {s t v : Nat} (h : s &&& t=s) (l : s.testBit v=true) : t.testBit v=true := by
  have e : (s &&& t).testBit v=true := by rw [h,l]
  rwa [Nat.testBit_and,l,Bool.true_and] at e

def Packed (z : Row) (b : Bool) (k : Nat) := (bank b k).testBit (word z 6 9)=true

theorem Packed.step {z : Row} {b : Bool} {k : Nat} (h : Packed z b k)
    (a : k<11) (m : z 5=drive b k) :
    Packed (Rule30.step z) b (k+1) ∧ (z 5=true ∨ z 6=firstBit b k) := by
  have q := checked b a
  constructor
  · apply pre_step z 5 9
    rw [m]
    exact andRight q.1 h
  rw [m]
  rcases q.2 with l|⟨l,r⟩
  · exact Or.inl l
  have f := andRight r h
  rw [zeroes_bit (by decide) (short ..),Center.word_bit z 6 (by decide),
    Int.natCast_zero,Int.add_zero,Bool.not_eq_true'] at f
  exact Or.inr (f.trans l.symm)

theorem renew {z : Row} (h : Packed z false 11) :
    (limit 6).testBit (word z 6 9)=true := by
  exact andRight (s:=bank false 11) (by decide +kernel) h

theorem launch {z : Row} (h : Packed z true 11) : z 6=true ∧ z 7=false := by
  have q : ∀ v : Fin 512,(bank true 11).testBit v.val=true →
      v.val.testBit 0=true ∧ v.val.testBit 1=false := by decide +kernel
  have f := q ⟨word z 6 9,short ..⟩ h
  dsimp only at f
  rw [Center.word_bit z 6 (by decide),Center.word_bit z 6 (by decide)] at f
  exact f

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback
