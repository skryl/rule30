import Rule30.Quad.CommandRise

/-!
On repeated implication, one of each two consecutive visits
accepts data. At every accepting visit of the translated schedule,
a single data substitution changes both the gate and the next
gate's ability to use data at the larger address.
-/
namespace Rule30.Quad.Command.Rise
open Rising (Bounded offset shift)
open Compact (alarm)
open Fresh (assign)

def built := Program.mk .imply []

theorem steady (n : Nat) : current built n=built := by
  induction n with
  | zero => rfl
  | succ n ih => rw [current,ih];rfl

theorem bounded (P : Program) (p : Bool) (u : Nat) : Bounded (seed P p u) (u+7) := by
  intro j hj
  rw [seed,if_neg (by omega),payload,Nat.testBit_or,Nat.testBit_shiftLeft,
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
      (show 32*(!p).toNat<2^6 by cases p <;> decide)
      (Nat.pow_le_pow_right (by decide) (show 6≤(j-1).toNat by omega))),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le Nat.lt_two_pow_self
      (Nat.pow_le_pow_right (by decide) (show u≤(j-1).toNat-6 by omega))),
    Bool.and_false,Bool.or_false]

def Active (x : Row) (r n : Nat) :=
  let D := offset r n
  let E := offset r (n+1)
  let a := atGate x r n
  activeAt a D ∧
  a (↑D+7)=data x n ∧
  run a 8 (↑D+1)=data x n ∧
  (activeAt (atGate x r (n+1)) E ↔ data x n=true) ∧
  ∀ d : Bool,
    let y := vary x r n d
    let z := received x r n d
    y (↑D+7)=d ∧ run y 8 (↑D+1)=d ∧
    (alarm.fires (shift (run y 8) D) ↔ d=true) ∧
    z (↑E+6)=(!d) ∧ (activeAt z E ↔ d=true) ∧
    ∀ b, inspect z E b=(!d || b)

variable {x : Row} {p : Bool} {r n : Nat}

theorem every (h : Bounded x r) (bound : 7≤r) (u : Input x built.wire p)
    (n : Nat) : Active x r n ↔ prior x n=true := by
  have w := continuing u n
  rw [steady,built.begin] at w
  have g := gate (aligned h n) (by decide) w
  have e : selective built.op := Or.inr (Or.inl rfl)
  constructor
  · intro a
    exact (g.activated e).mp a.1
  intro t
  have rcv (d : Bool) : At (received x r n d) (offset r (n+1)) .imply d := by
    have z := receiver h bound u n d
    rw [steady,steady,t] at z
    exact z
  have q := (rcv (data x n)).activated e
  rw [actual h n] at q
  have s := aligned h n 7 (by decide)
  rw [shift,Remote.Store.view] at s
  change atGate x r n (↑(offset r n)+7)=data x n at s
  have first := g.2.1
  rw [s,t] at first
  refine ⟨(g.activated e).mpr t,s,first,q,?_⟩
  intro d
  have f := sender h u n d
  dsimp only at f
  rw [steady,t] at f
  exact ⟨f.1,f.2.1,f.2.2,(rcv d).1,(rcv d).activated e,(rcv d).2.2.2⟩

theorem indefinitely (p : Bool) (u n : Nat) :
    let r := u+7
    let x := seed built p u
    r+(2*n+2)*272<offset r n ∧ offset r n<offset r (n+1) ∧
    time r n+distance r n=time r (n+1) ∧
    (Active x r n ∨ Active x r (n+1)) := by
  have h := prepared built p u
  have a := bounded built p u
  have b := every a (by omega) h
  refine ⟨Rising.ahead _ _,Rising.increasing _ _,interval _ _,?_⟩
  rw [b n,b (n+1)]
  apply repeated h
  right
  rw [steady]
  rfl

end Rule30.Quad.Command.Rise
