import Rule30.TwoFiveWrittenGate

/-! Compare the newly written amount with a chosen threshold.
The physical input has a fixed bias so that the physical borrow
always vanishes. The high bit still depends on the whole carry
chain. Threshold zero gives the positive test after subtraction. -/
namespace Rule30.Two.Feedback.Five.Written

structure Cmd where
  count : Nat
  k : Nat
  a : Nat
  cut : Nat
  pos : 0<k
  size : a≤4^k
  bound : cut≤4^k
  deriving DecidableEq, Repr

namespace Cmd

def width (a m : Nat) := Joint.width (max a m)+1

def ofNat (n a m : Nat) : Cmd where
  count := n
  k := width a m
  a := a
  cut := m
  pos := by unfold width;omega
  size := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_of_lt (Joint.width_ok _))
  bound := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_of_lt (Joint.width_ok _))

def bias (u : Cmd) := 2*4^u.k-1-u.cut

theorem bias.eq (u : Cmd) : u.bias+1+u.cut=2*4^u.k ∧ 0<u.bias := by
  have span : 4^1≤4^u.k := Nat.pow_le_pow_right (by decide) u.pos
  have := u.bound
  unfold bias
  omega

def debit (u : Cmd) : Rearm.Command :=
  ⟨u.count,u.k,u.a+u.bias,by
    rw [Nat.pow_succ]
    have := u.size
    have := bias.eq u
    omega⟩

def value (u : Cmd) (x : Row) := Stationary.value u.debit x-u.bias
def amount (u : Cmd) (q : Bool) := u.a-(!q).toNat
def pulse (u : Cmd) (q : Bool) := decide (u.cut<u.amount q)

theorem clear (u : Cmd) (q : Bool) : u.debit.apply q=false := by
  have p : u.debit.a≠0 := by change u.a+u.bias≠0;have := bias.eq u;omega
  rw [Rearm.Command.apply,decide_eq_false p,Bool.and_false]

theorem action (u : Cmd) (q : Bool) : acted u.debit q=u.pulse q := by
  rw [acted,clear,Bool.toNat_false,Nat.mul_zero,Nat.add_zero,pulse,amount]
  change decide (2*4^u.k+(!q).toNat≤u.a+u.bias)=_
  have := bias.eq u
  exact decide_eq_decide.mpr (by omega)

def gate (u : Cmd) := tile u.debit u.pos

def returned (u : Cmd) (x : Row) := u.debit.tile.exit x

structure Trace (u : Cmd) (x : Row) : Prop where
  arithmetic : Written.Trace u.debit x
  borrow : u.returned x 0=false
  exactWrite : Stationary.value u.debit x+(!x 0).toNat=u.a+u.bias
  result : u.value x=u.amount (x 0)
  sensor : u.returned x 3=decide (u.cut<u.value x)
  next : u.gate.exit x 0=decide (u.cut<u.value x)

variable {u : Cmd} {x : Row}

theorem trace (h : Written.Trace u.debit x) : Trace u x := by
  have b : u.returned x 0=false := h.borrow.trans (u.clear _)
  have e := Stationary.write h.step
  rw [h.borrow,u.clear,Bool.toNat_false,Nat.mul_zero,Nat.add_zero] at e
  change Stationary.value u.debit x+(!x 0).toNat=u.a+u.bias at e
  have v : u.value x=u.amount (x 0) := by unfold value amount;omega
  have s : u.gate.exit x 0=decide (u.cut<u.value x) := by
    rw [v]
    exact h.output.trans (u.action _)
  exact ⟨h,b,e,v,h.sent.symm.trans s,s⟩

theorem Trace.zero (h : Trace u x) (z : u.cut=0) :
    u.gate.exit x 0=false ↔ u.value x=0 := by
  rw [h.next,z,decide_eq_false_iff_not]
  omega

/-- If a is exactly one above the threshold, both final borrows
are zero and both different sensor values are possible. -/
theorem Trace.sensitive (h : Trace u x) (touch : u.a=u.cut+1) :
    u.gate.exit x 0=x 0 := by
  rw [h.next,h.result,amount,touch]
  cases x 0 <;> simp

end Cmd
end Rule30.Two.Feedback.Five.Written
