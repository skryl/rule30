import Rule30.LampStopBorrowToggleWriteDigit

/-!
Each digit pair is encoded independently. A block at any position in
the script consumes the actual incoming register and leaves the final
carry or borrow for any later command. The answer is the little-endian
sequence of raw sites, with no carry calculation at readout.
-/
namespace Rule30.LampStop.Borrow.Toggle.Write.Arithmetic
set_option Elab.async false
set_option maxHeartbeats 1000000

def block (sub : Bool) (w a b : Nat) : List Op :=
  (List.range w).map fun i => .change (op sub (a.testBit i,b.testBit i))

def result (sub : Bool) (x : Row) (n : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => result sub x n i + 2^i*(digit sub x (n+i)).toNat

variable {u v : List Op} {x : Row} {s sub : Bool} {n i w a b : Nat}

@[simp] theorem length (sub : Bool) (w a b : Nat) : (block sub w a b).length=w := by
  simp [block]

theorem range (sub : Bool) (x : Row) (n i : Nat) : result sub x n i<2^i := by
  induction i with
  | zero => simp [result,Nat.mod_one]
  | succ i ih =>
    rw [result,Nat.pow_succ]
    cases digit sub x (n+i) <;> simp only [Bool.toNat_false,Bool.toNat_true,Nat.mul_zero,Nat.mul_one] <;> omega

theorem pair (h : Fits x (Finite.install (u ++ block sub w a b ++ v) s)) (l : i<w) :
    digit sub x (u.length+i)=(a.testBit i ^^ b.testBit i ^^ carry x (u.length+i)) ∧
    carry x (u.length+i+1)=(op sub (a.testBit i,b.testBit i)).apply (carry x (u.length+i)) := by
  apply step (p:=(a.testBit i,b.testBit i)) h (by simp;omega)
  rw [List.getElem_append_left (by simp;omega),List.getElem_append_right (by omega)]
  simp [block,Nat.add_sub_cancel_left]

private theorem plus (x y g : Bool) :
    x.toNat+y.toNat+g.toNat=(x ^^ y ^^ g).toNat+
      2*((op false (x,y)).apply g).toNat := by
  cases x <;> cases y <;> cases g <;> rfl

private theorem minus (x y g : Bool) :
    x.toNat+2*((op true (x,y)).apply g).toNat=
      y.toNat+g.toNat+(x ^^ y ^^ g).toNat := by
  cases x <;> cases y <;> cases g <;> rfl

theorem add (h : Fits x (Finite.install (u ++ block false w a b ++ v) s)) (l : i≤w) :
    a%2^i+b%2^i+(carry x u.length).toNat=
      result false x u.length i + 2^i*(carry x (u.length+i)).toNat := by
  induction i with
  | zero => simp [result,Nat.mod_one]
  | succ i ih =>
    have pre := ih (by omega)
    obtain ⟨m,r⟩ := pair h (i:=i) (by omega)
    have q := congrArg (2^i*·) (plus (a.testBit i) (b.testBit i) (carry x (u.length+i)))
    simp only [Nat.mul_add,←Nat.mul_assoc,←m,←r,Nat.toNat_testBit] at q
    rw [Nat.mod_pow_succ,Nat.mod_pow_succ (x:=b),result,Nat.pow_succ,←Nat.add_assoc u.length i]
    omega

theorem subtract (h : Fits x (Finite.install (u ++ block true w a b ++ v) s)) (l : i≤w) :
    a%2^i + 2^i*(carry x (u.length+i)).toNat=
      b%2^i+(carry x u.length).toNat+result true x u.length i := by
  induction i with
  | zero => simp [result,Nat.mod_one]
  | succ i ih =>
    have pre := ih (by omega)
    obtain ⟨m,r⟩ := pair h (i:=i) (by omega)
    have q := congrArg (2^i*·) (minus (a.testBit i) (b.testBit i) (carry x (u.length+i)))
    simp only [Nat.mul_add,←Nat.mul_assoc,←m,←r,Nat.toNat_testBit] at q
    rw [Nat.mod_pow_succ,Nat.mod_pow_succ (x:=b),result,Nat.pow_succ,←Nat.add_assoc u.length i]
    omega

end Rule30.LampStop.Borrow.Toggle.Write.Arithmetic
