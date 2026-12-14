import Rule30.Quad.Receiver

/-!
An intervention lemma for the adjacent physical sites. Changing the
key at the input of the receiver and changing those same two bits
at contact have the same effect on every later packet. The entire
left continuation is preserved. No edits are used for ordinary runs.
-/
namespace Rule30.Quad
open Packet
open Preload (Bits Before)

structure Port (x : Row) (j : Int) (m : Nat) (v : Bits) (w s : Q) : Prop where
  strip : Before x j m (undo 6 v)
  window : Has x j 142 (mixed w s)

def raw : Q → Q
  | 0 => 2
  | 1 => 1
  | 2 => 0
  | 3 => 2

def readPair (x : Row) (j : Int) := (x (j+115)).toNat + 2*(x (j+116)).toNat

def edit (x : Row) (j : Int) (w t : Q) : Row := fun i =>
  if i=j+115 then x i ^^ ((w.val ^^^ t.val).testBit 0)
  else if i=j+116 then x i ^^ ((w.val ^^^ t.val).testBit 1)
  else x i

variable {x : Row} {j : Int} {m : Nat} {v : Bits} {w s : Q}

theorem Port.read (h : Port x j m v w s) : readPair x j = ((raw s).val ^^^ w.val) := by
  have ok : ∀ w s : Q, ((mixed w s).testBit 115).toNat + 2*((mixed w s).testBit 116).toNat =
      ((raw s).val ^^^ w.val) := by decide +kernel
  have a := h.window 115 (by decide)
  have b := h.window 116 (by decide)
  change (mixed w s).testBit 115 = x (j+115) at a
  change (mixed w s).testBit 116 = x (j+116) at b
  rw [readPair,←a,←b,ok]

theorem Port.run (h : Port x j m v w s) :
    Before (Rule30.run x 72) (j+72) m v ∧ Register (Rule30.run x 72) (j+72) (mix w s) :=
  decode h.window h.strip

theorem changes (x : Row) (j : Int) (w t : Q) (i : Int) :
    edit x j w t i ≠ x i ↔
    (i=j+115 ∧ (w.val ^^^ t.val).testBit 0) ∨
    (i=j+116 ∧ (w.val ^^^ t.val).testBit 1) := by
  by_cases a : i=j+115
  · have b : ¬ i=j+116 := by omega
    unfold edit
    rw [if_pos a]
    simp only [a,b,show ¬j+115=j+116 by omega,true_and,false_and,or_false]
    cases x (j+115) <;> cases (w.val ^^^ t.val).testBit 0 <;> decide
  by_cases b : i=j+116
  · unfold edit
    rw [if_neg a,if_pos b]
    simp only [a,b,show ¬j+116=j+115 by omega,true_and,false_and,false_or]
    cases x (j+116) <;> cases (w.val ^^^ t.val).testBit 1 <;> decide
  simp [edit,a,b]

private theorem assigned (w t : Q) (i : Nat) :
    (t.val <<< 115).testBit i =
    if i=115 then (w.val <<< 115).testBit i ^^ ((w.val ^^^ t.val).testBit 0)
    else if i=116 then (w.val <<< 115).testBit i ^^ ((w.val ^^^ t.val).testBit 1)
    else (w.val <<< 115).testBit i := by
  split
  · subst i;decide +revert +kernel
  split
  · subst i;decide +revert +kernel
  rw [Nat.testBit_shiftLeft,Nat.testBit_shiftLeft]
  by_cases lo : i<115
  · simp [lo,Nat.not_le.mpr lo]
  have b : 4 ≤ 2^(i-115) := Nat.pow_le_pow_right (show 0<2 by decide) (show 2≤i-115 by omega)
  rw [Nat.testBit_lt_two_pow (by omega),Nat.testBit_lt_two_pow (by omega)]

theorem Port.change (h : Port x j m v w s) (t : Q) : Port (edit x j w t) j m v t s := by
  constructor
  · intro i hi
    rw [edit,if_neg (by omega),if_neg (by omega)]
    exact h.strip i hi
  intro i hi
  rw [edit,←h.window i hi,mixed,mixed,Nat.testBit_xor,Nat.testBit_xor,assigned w t i]
  by_cases a : i=115
  · simp [a,Bool.xor_assoc]
  by_cases b : i=116
  · simp [b,Bool.xor_assoc]
  simp [a,b,show ¬j+↑i=j+115 by omega,show ¬j+↑i=j+116 by omega]

/-- Both adjacent sites are essential on a type-1 arrival.
All four words lead to different canonical register states. -/
theorem independent (w t : Q) : mix w 1 = mix t 1 ↔ w=t :=
  by decide +revert +kernel

theorem Port.written (h : Port x j m v w 1) (q : Q) :
    ∃ t : Q, Before (Rule30.run (edit x j w t) 72) (j+72) m v ∧
      Register (Rule30.run (edit x j w t) 72) (j+72) q := by
  let inv (a : Q) : Q := if a=0 then 2 else if a=1 then 0 else if a=2 then 1 else 3
  have all : ∀ a : Q, mix (inv a) 1 = a := by decide +kernel
  let t := inv q
  have e := all q
  rw [←e]
  exact ⟨t,(h.change t).run⟩

end Rule30.Quad
