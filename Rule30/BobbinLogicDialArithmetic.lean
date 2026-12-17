import Rule30.BobbinLogicDialCarry

/-! One conditional generalized Collatz step, with an unbounded generated
operand and an arbitrary successor prefix for each branch. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Reel.Dial
set_option Elab.async false

def lane (op : Digit → Scale.Op) (extra : Digit → Nat) (z : Digit → Tape) : Digit → Tape :=
  fun p => Drift.command 4 (Scale.route (op p)) (z p ++ Scale.unary (extra p))

theorem update (r m n k : Nat) (op : Digit → Scale.Op) (extra : Digit → Nat)
    (z : Digit → Tape) (p : Digit) (e : phase (total r m n) = p)
    (h : total r m n = Scale.denom (op p) * k) :
    Spool.tape (carry r (lane op extra z) 4 m n) (6*r+84+(Scale.route (op p)).length) =
      Scale.start (z p) (extra p + Scale.factor (op p) * k) := by
  have g := retain r (lane op extra z) 4 m n
  rw [e,h] at g
  rw [carry,Spool.launch] at g ⊢
  rw [turns.add,g]
  have a := Drift.compute (op p) k (z p ++ Scale.unary (extra p))
  rw [Scale.start,Scale.start,List.append_assoc] at a
  rw [Scale.start,Scale.unary,Action.rep.add]
  exact a

def operation (p : Digit) : Scale.Op := if p = 0 then .pop else .thrice
def offset (p : Digit) : Nat := if p = 0 then 0 else 1
def successor (N : Nat) := if N%5 = 0 then N/5 else 3*N+1
def duration (N : Nat) := if N%5 = 0 then 35 else 38

/-- A single installation for all m,n. The zero residue divides the
generated register by five. The other four triple it and add one. -/
theorem collatz (r m n : Nat) (z : Digit → Tape) :
    Spool.tape (carry r (lane operation offset z) 4 m n)
        (6*r+84+duration (total r m n)) =
      Scale.start (z (phase (total r m n))) (successor (total r m n)) := by
  let N := total r m n
  by_cases h : N%5 = 0
  · have e : phase N = 0 := Fin.ext h
    have a := update r m n (N/5) operation offset z (phase N) rfl (by
      rw [e,show Scale.denom (operation 0) = 5 by rfl]
      change N = _
      omega)
    rw [show duration N = 35 by rw [duration,if_pos h],
        show successor N = N/5 by rw [successor,if_pos h]]
    rw [e,show (Scale.route (operation 0)).length = 35 by rfl,
      show offset 0 = 0 by rfl,show Scale.factor (operation 0) = 1 by rfl,
      Nat.one_mul,Nat.zero_add] at a
    rw [show phase (total r m n) = 0 from e]
    exact a
  have e : phase N ≠ 0 := fun q => h (congrArg Fin.val q)
  have a := update r m n N operation offset z (phase N) rfl (by
    rw [operation,if_neg e,show Scale.denom .thrice = 1 by rfl,Nat.one_mul])
  rw [operation,if_neg e,offset,if_neg e,show Scale.factor .thrice = 3 by rfl,
    Nat.add_comm 1] at a
  rw [show duration N = 38 by rw [duration,if_neg h],
    show successor N = 3*N+1 by rw [successor,if_neg h]]
  exact a

end Rule30.ForwardLoom.Bobbin.Fifo.Reel.Dial
