import Rule30.FrontPass

/-!
Four independent literal operands in fourteen moving rays. At each
activation a two-tick Toffoli writes the target. The upper enable
selects whether that answer is committed at tick 32. On commit,
the second control reverses before the next Toffoli. The complete
launcher and all other bits of the right half-line are restored.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Accumulator
open Ruler

def word (d a b c : Bool) : Nat :=
  0x3564 ||| (d.toNat <<< 11) ||| (b.toNat <<< 4) ||| (a.toNat <<< 1) ||| c.toNat

def seed (d a b c : Bool) : Row := fun j =>
  if j<0 then false else (word d a b c).testBit j.toNat

def Ready (x : Row) (d a b c : Bool) := Packed x 0 (word d a b c)

variable {x : Row} {d a b c : Bool}

theorem seed.ready (d a b c : Bool) : Ready (seed d a b c) d a b c := by
  intro i
  simp [seed]

/-- Raw controls at 11, 1 and 4. Target at 0. -/
theorem spelling (d a b c : Bool) (i : Nat) :
    (word d a b c).testBit i=
    if i=0 then c else if i=1 then a else if i=4 then b else if i=11 then d else
      (0x3564:Nat).testBit i := by
  by_cases h : i<14
  · have table (d a b c : Bool) (j : Fin 14) :
        (word d a b c).testBit j.val=
        if j.val=0 then c else if j.val=1 then a else if j.val=4 then b else
        if j.val=11 then d else (0x3564:Nat).testBit j.val := by
      decide +revert +kernel
    exact table d a b c ⟨i,h⟩
  have w : word d a b c<2^14 := by decide +revert +kernel
  have p : 2^14≤2^i := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le w p),if_neg (by omega),if_neg (by omega),
    if_neg (by omega),if_neg (by omega),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show 0x3564<2^14 by decide) p)]

theorem Ready.bits (h : Ready x d a b c) :
    x 0=c ∧ x 1=a ∧ x 4=b ∧ x 11=d := by
  have e (i : Nat) := (h i).trans (spelling d a b c i)
  exact ⟨e 0,e 1,e 4,e 11⟩

theorem Ready.write (h : Ready x d a b c) :
    frame x 2 0=(c ^^ (a && b)) ∧ frame x 2 1=a := by
  have p := h.after 2
  have table (d a b c : Bool) :
      (evolve (word d a b c) 2).testBit 0=(c ^^ (a && b)) ∧
      (evolve (word d a b c) 2).testBit 1=a := by decide +revert +kernel
  exact ⟨(p 0).trans (table d a b c).1,(p 1).trans (table d a b c).2⟩

private theorem check (d a b c : Bool) :
    evolve (word d a b c) 32=word d a (b ^^ d) (c ^^ (d && a && b)) := by
  decide +revert +kernel

theorem Ready.next (h : Ready x d a b c) :
    Ready (frame x 32) d a (b ^^ d) (c ^^ (d && a && b)) := by
  have p := h.after 32
  rw [check] at p
  exact p

/-- In the enabled case, the early answer itself is the target fed
into the next operation. Its second control has changed by then. -/
theorem Ready.link (h : Ready x true a b c) :
    Ready (frame x 32) true a (!b) (frame x 2 0) ∧
    frame x 34 0=(frame x 2 0 ^^ (a && !b)) := by
  have p : Ready (frame x 32) true a (!b) (frame x 2 0) := by
    rw [h.write.1]
    simpa using h.next
  exact ⟨p,by rw [show 34=32+2 by decide,add];exact p.write.1⟩

def second (d b : Bool) : Nat → Bool
  | 0 => b
  | n+1 => second d b n ^^ d

def target (d a b c : Bool) : Nat → Bool
  | 0 => c
  | n+1 => target d a b c n ^^ (d && a && second d b n)

theorem Ready.forever (h : Ready x d a b c) (n : Nat) :
    Ready (frame x (32*n)) d a (second d b n) (target d a b c n) := by
  induction n with
  | zero => simpa only [Nat.mul_zero,origin,second,target] using h
  | succ n ih => rw [Nat.mul_succ,add,second,target];exact ih.next

theorem Ready.repeat (h : Ready x true a b c) (n : Nat) :
    Ready (frame x (32*n+32)) true a (!(frame x (32*n) 4)) (frame x (32*n+2) 0) ∧
    frame x (32*n+34) 0=(frame x (32*n+2) 0 ^^ (a && !(frame x (32*n) 4))) := by
  have p := h.forever n
  rw [p.bits.2.2.1,add x (32*n) 32,add x (32*n) 2,add x (32*n) 34]
  exact p.link

end Rule30.Rotor.Front.Pair.Compass.Accumulator
