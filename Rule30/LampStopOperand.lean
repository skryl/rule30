import Rule30.LampStopGate

/-!
One physical site supplies a veto at one of two neighboring dates.
A bit generated next to it chooses the date. In either case the site
was high one, three or five ticks earlier. The packed table checks all
16,384 input extensions needed for the nine-row cone in parallel.
-/
namespace Rule30.LampStop.Operand
open Plan.Packed Quick.Seven.Library.Steer.Motor
set_option Elab.async false
set_option maxHeartbeats 10000000

private def allBits := ones (2^14)
private def invert (x : Nat) := x ^^^ allBits
private def input (i : Nat) :=
  if i<7 then (if cruise.testBit (23+i) then allBits else 0)
  else invert (Center.Masks.zeroes 14 (i-7))
private def build : Nat → Nat
  | 0 => 0
  | i+1 => join (2^14) i (build i) (input i)
private def table : Nat → Nat
  | 0 => build 21
  | t+1 => update (2^14) (table t)
private def wire (t k : Nat) := (table t >>> (2^14*(9+k-t))) &&& allBits

private def high (d : Nat) := wire (4+d) 1 ||| wire (6+d) 1 ||| wire (8+d) 1
private def test := (invert (wire 9 0) &&& high 0) ||| (wire 9 0 &&& high 1)

private theorem verified : test=allBits := by decide +kernel


variable {x : Row} {j : Int} {w u t n i : Nat}

private theorem source (l : u<2^14) (hi : i<n) :
    bit (2^14) (build n) i u = (input i).testBit u := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [build]
    by_cases b : i<n
    · rw [join_left l b]
      exact ih b
    rw [show i=n by omega,join_right (Nat.le_refl n)]
    simp [bit]

private theorem actual (h : Ready x j w) (hi : i+2*t<21) :
    bit (2^14) (table t) i (w%2^14) = run x t (j+23+↑t+↑i) := by
  induction t generalizing i with
  | zero =>
    have l := Nat.mod_lt w (by decide : 0<2^14)
    rw [table,source l (by omega),run,input]
    by_cases small : i<7
    · rw [if_pos small,show j+23+↑(0:Nat)+↑i=j+↑(23+i:Nat) by omega,
        ←h.head.word _ (by omega)]
      cases cruise.testBit (23+i) <;> simp [allBits,l]
    rw [if_neg small,show j+23+↑(0:Nat)+↑i=j+30+↑(i-7:Nat) by omega,
      h.data,invert,Nat.testBit_xor,Center.Masks.zeroes_bit (by omega) l,
      Nat.testBit_mod_two_pow,decide_eq_true (by omega : i-7<14)]
    simp [allBits,l]
  | succ t ih =>
    rw [table,update_bit,ih (by omega),ih (by omega),ih (by omega),run,step]
    congr 2 <;> omega

private theorem read (h : Ready x j w) (ht : t≤9) (hi : i≤2) :
    (wire t i).testBit (w%2^14) = run x t (j+32+↑i) := by
  rw [wire,Nat.testBit_and,allBits,ones_bit,decide_eq_true (Nat.mod_lt w
    (by decide : 0<2^14)),Bool.and_true,Nat.testBit_shiftRight]
  change bit (2^14) (table t) (9+i-t) (w%2^14)=_
  rw [actual h (by omega)]
  congr 1
  omega


def arm (x : Row) (j : Int) := run x 9 (j+32)

def date (x : Row) (j : Int) := if arm x j then 10 else 9

def veto (x : Row) (j : Int) := run x (date x j) (j+33)

theorem slots (x : Row) (j : Int) : date x j=9 ∨ date x j=10 := by
  unfold date
  split <;> simp

theorem recent (h : Ready x j w) :
    run x (date x j-1) (j+33)=true ∨ run x (date x j-3) (j+33)=true ∨
    run x (date x j-5) (j+33)=true := by
  have y := congrArg (fun m => Nat.testBit m (w%2^14)) verified
  have all : allBits.testBit (w%2^14)=true :=
    by simp only [allBits,ones_bit,decide_eq_true (Nat.mod_lt w (by decide : 0<2^14))]
  simp only [test,invert,high,Nat.testBit_or,Nat.testBit_and,Nat.testBit_xor,all,
    read h (t:=9) (by decide) (i:=0) (by decide),
    read h (t:=4+0) (by decide) (i:=1) (by decide),read h (t:=4+1) (by decide) (i:=1) (by decide),
    read h (t:=6+0) (by decide) (i:=1) (by decide),read h (t:=6+1) (by decide) (i:=1) (by decide),
    read h (t:=8+0) (by decide) (i:=1) (by decide),read h (t:=8+1) (by decide) (i:=1) (by decide),
    show j+32+↑(0:Nat)=j+32 by omega,show j+32+↑(1:Nat)=j+33 by omega] at y
  unfold date arm
  cases e : run x 9 (j+32) <;> simp [e] at y ⊢ <;> exact y.elim
    (fun p => p.elim (fun a => .inr (.inr a)) (fun b => .inr (.inl b))) Or.inl

end Rule30.LampStop.Operand
