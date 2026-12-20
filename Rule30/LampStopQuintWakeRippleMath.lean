import Rule30.LampStopQuintWakeRipple

/-!
A word of digit pairs is a pair of equally wide binary integers,
least significant digit first. Collecting just the indicated raw
sum cells, and one last raw carry cell, gives their full sum.
-/
namespace Rule30.LampStop.Quint.Wake.Ripple
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 14000

def operand (f : Digit → Bool) : List Digit → Nat
  | [] => 0
  | p::w => (f p).toNat + 2 * operand f w

def sums (c : Bool) : List Digit → Nat
  | [] => 0
  | p::w => (sum c p).toNat + 2 * sums (nextBit c p) w

def collect (x : Row) (u : List Digit) : List Digit → Nat
  | [] => 0
  | p::w => (run x (time u+1352) (-380-↑(distance u))).toNat +
      2*collect x (u++[p]) w

theorem fits (c : Bool) (w : List Digit) : sums c w < 2^w.length := by
  induction w generalizing c with
  | nil => simp [sums]
  | cons p w ih =>
    have u := ih (nextBit c p)
    rw [sums,List.length_cons,Nat.pow_succ]
    cases sum c p <;> simp <;> omega

theorem law (c : Bool) (w : List Digit) :
    c.toNat+operand Prod.fst w+operand Prod.snd w =
    sums c w + 2^w.length * (carry c w).toNat := by
  induction w generalizing c with
  | nil => simp [operand,sums,carry]
  | cons p w ih =>
    have e := arithmetic c p
    have q := ih (nextBit c p)
    rw [operand,operand,sums,carry,List.length_cons,Nat.pow_succ,Nat.mul_comm _ 2,
      Nat.mul_assoc]
    omega

theorem overflow (c : Bool) (w : List Digit) :
    carry c w=true ↔ 2^w.length ≤ c.toNat+operand Prod.fst w+operand Prod.snd w := by
  rw [law]
  have e := fits c w
  cases carry c w <;> simp <;> omega

variable {x : Row} {c : Bool}

theorem collected (h : Pair x 0 true c) (u w : List Digit) :
    collect (load x (u++w)) u w=sums (carry c u) w := by
  induction w generalizing u with
  | nil => rfl
  | cons p w ih =>
    have e : carry c (u++[p])=nextBit (carry c u) p := by
      clear h ih
      induction u generalizing c with
      | nil => rfl
      | cons q u a =>
        rw [List.cons_append,carry,carry]
        exact a (c:=nextBit c q)
    have q := ih (u++[p])
    rw [List.append_assoc,List.singleton_append,e] at q
    rw [collect,read h _ _ _,q,sums]

theorem addition (h : Pair x 0 true c) (w : List Digit) :
    let y := load x w
    c.toNat+operand Prod.fst w+operand Prod.snd w =
      collect y [] w + 2^w.length * (run y (time w) (75-↑(distance w))).toNat := by
  have a := collected h [] w
  rw [List.nil_append,carry] at a
  have q := (finish h w).probes.2.1
  rw [show -(↑(distance w):Int)+75=75-↑(distance w) by omega] at q
  dsimp only
  rw [a,q,law]

end Rule30.LampStop.Quint.Wake.Ripple
