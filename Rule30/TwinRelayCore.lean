import Rule30.Twin

/-!
A three-pass suffix interface. If the three carry values at a cut
are known, a local transform prepares any desired rest of the tape
three passes later. More than six positions past the cut this
transform only looks at the current bit and its six predecessors.
-/
namespace Rule30.Twin.Loop
open RingScan RingScan.Carry

def drop (x : Tape) (j : Nat) : Tape := fun i => x (j+i)

def back (q : Carry) (x : Tape) : Tape
  | 0 => x 0 ^^ q.opened
  | 1 => x 1 ^^ (x 0 || q.bit)
  | i+2 => x (i+2) ^^ (x (i+1) || x i)

def prepare (y : Tape) := back cold (back hot (back cold y))

variable {x y : Tape} {j : Nat} {q : Carry}

theorem backward (x : Tape) (j : Nat) :
    back (state x j) (drop (scan x) j)=drop x j := by
  funext i
  match i with
  | 0 =>
    rw [back,drop,drop,Nat.add_zero,emitted]
    simp [Bool.xor_assoc]
  | 1 =>
    rw [back,drop,drop,drop,Nat.add_zero,emitted,open_next]
    simp [Bool.xor_assoc]
  | i+2 =>
    rw [back,drop,drop,drop,drop,← Nat.add_assoc j i 2,← Nat.add_assoc j i 1,
      emitted,open_next]
    change ((x (j+i+2) ^^ (scan x (j+i+1) || scan x (j+i))) ^^
      (scan x (j+i+1) || scan x (j+i)))=_
    simp [Bool.xor_assoc]

theorem injective (w : back q x=back q y) : x=y := by
  funext i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    have a := congrFun w i
    match i with
    | 0 => exact Bool.xor_left_inj.mp a
    | 1 =>
      rw [back,back,ih 0 (by decide)] at a
      exact Bool.xor_left_inj.mp a
    | i+2 =>
      rw [back,back,ih i (by omega),ih (i+1) (by omega)] at a
      exact Bool.xor_left_inj.mp a

theorem suffix (a : state x j=q) (w : drop x j=back q y) :
    drop (scan x) j=y := by
  subst q
  exact injective ((backward x j).trans w)

def done : Triple := ⟨cold,hot,cold⟩

theorem preserved (a : track x j=done) (w : drop x j=prepare y) :
    drop (passes x 3) j=y :=
  suffix (congrArg Triple.z a)
    (suffix (congrArg Triple.y a) (suffix (congrArg Triple.x a) w))

end Rule30.Twin.Loop
