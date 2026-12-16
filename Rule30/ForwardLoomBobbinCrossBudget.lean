import Rule30.ForwardLoomBobbinCrossRead

/-! Direct nesting of these two decoders spends at least a factor
of 49 per instruction. The bound concerns jumps to complete initial
FIFO states of the same two compilers. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Cross
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

def Dense (d : Switch.Decoder) := ∀i b,49≤(d.packet i b).length

theorem packetSize : Dense Switch.decoder ∧ Dense decoder := by
  unfold Dense
  decide +kernel

theorem keySize (p q : Digit) (u : Tape) : u.length≤(steer p q u).length := by
  induction u generalizing p with
  | nil => exact Nat.zero_le _
  | cons r u ih =>
    rw [steer,List.length_append,List.length_cons,List.length_cons]
    have := ih (r+4)
    omega

theorem bankFloor {d : Switch.Decoder} (h : Dense d) (a : Bool) (w : Word) :
    49*w.length≤(d.bank a w).length := by
  induction w with
  | nil => exact Nat.zero_le _
  | cons x w ih =>
    rw [Switch.Decoder.bank,List.flatMap_cons,←Switch.Decoder.bank,List.length_append,
      List.length_cons,Nat.mul_succ]
    have := h a x
    omega

theorem floor {d : Switch.Decoder} (h : Dense d) (s t : State) :
    49*(s.ones.length+t.ones.length)≤(d.program s t).length := by
  have f (a : Bool) (z : State) : 49*z.ones.length≤(d.bank a
      (steer (d.cursor a) z.write z.ones)).length :=
    Nat.le_trans (Nat.mul_le_mul_left _ (keySize _ _ _)) (bankFloor h _ _)
  rw [Switch.Decoder.program,List.length_append,Nat.mul_add]
  exact Nat.add_le_add (f false s) (f true t)

theorem singleSize (n : Nat) (s t : State) (a : Bool) :
    49*(s.ones.length+t.ones.length)+2≤(scan 0 (Switch.seed n s t a)).ones.length := by
  have f : 49*(s.ones.length+t.ones.length)≤(Switch.program s t).length :=
    floor packetSize.1 s t
  rw [Switch.seed,Switch.page,Release.layout _ _ _ (Nat.zero_le _)]
  simp only [Switch.card,List.length_append,List.length_map,List.length_cons,List.length_nil]
  omega

theorem crossSize (n : Nat) (s t : State) (xs : Row) :
    49*(s.ones.length+t.ones.length)+2≤(scan 0 (seed n s t xs)).ones.length := by
  have f := floor packetSize.2 s t
  rw [seed,page,Release.layout _ _ _ (Nat.zero_le _)]
  simp only [card,front,List.length_append,List.length_map,List.length_cons,List.length_nil]
  omega

inductive Link : State → State → Prop where
  | single (n : Nat) (s t : State) (a b : Bool) :
    Link (scan 0 (Switch.seed n s t a)) (if b then t else s)
  | cross (n : Nat) (s t : State) (xs : Row) (b : Bool) :
    Link (scan 0 (seed n s t xs)) (if b then t else s)

theorem spent {s t : State} (h : Link s t) : 49*t.ones.length+2≤s.ones.length := by
  cases h with
  | single n x y a b => have := singleSize n x y a;split <;> omega
  | cross n x y xs b => have := crossSize n x y xs;split <;> omega

theorem budget (f : Nat → State) (n : Nat) (h : ∀i,i<n → Link (f i) (f (i+1))) :
    49^n * (24*(f n).ones.length+1) ≤ 24*(f 0).ones.length+1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have g := spent (h n (by omega))
    rw [Nat.pow_succ,Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (by omega)) (ih (fun i l => h i (by omega)))

theorem finite (f : Nat → State) : ¬∀i, Link (f i) (f (i+1)) := by
  intro h
  have a (n : Nat) : n+(f n).ones.length≤(f 0).ones.length := by
    induction n with
    | zero => simp
    | succ n ih => have := spent (h n);omega
  have := a ((f 0).ones.length+1)
  omega

end Rule30.ForwardLoom.Bobbin.Fifo.Cross
