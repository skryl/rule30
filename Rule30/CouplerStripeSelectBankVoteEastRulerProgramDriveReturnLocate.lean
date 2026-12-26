import Rule30.CouplerStripeSelectBankVoteEastRulerProgramDriveReturnBound

/-! Compute the rightmost changed ray in a packed moving suffix.
A nonzero difference is a complete certificate, even if one
only inspected a short suffix. The edge bound provides a
terminating fallback for any nonempty finite row. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return.Spine
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
open Switch.Register (right Shared Cycle)
attribute [local irreducible] cell Switch.Register.right

open Plan.Packed (pack pack_bit)

def emptyEast (x : Row) (j : Nat) := ∀i : Int, ↑j<i → x i=false

def sample (x : Row) (j : Nat) (a : Int) :=
  pack (fun i => x (a+↑i)) (↑j-a+1).toNat

def delta (x : Row) (j : Nat) (a : Int) (t : Nat) :=
  let u := sample x j a
  walk u t ^^^ u

def locate (x : Row) (j : Nat) (a : Int) (t : Nat) :=
  a+↑(delta x j a t).log2

structure Mark (x : Row) (t : Nat) (o : Int) : Prop where
  same : Cycle x (o+1) t
  diff : right x t o=(!x o)

variable {x : Row} {j t : Nat} {a m i o : Int}

theorem suffix (h : emptyEast x j) (a : Int) :
    Suffix x 0 a (sample x j a) := by
  intro i
  rw [start,sample,pack_bit]
  by_cases w : i<(↑j-a+1).toNat
  · rw [decide_eq_true w,Bool.true_and]
  rw [decide_eq_false w,Bool.false_and,h _ (by omega)]

theorem bit (h : emptyEast x j) (a : Int) (t k : Nat) :
    (delta x j a t).testBit k=(right x t (a+↑k) ^^ x (a+↑k)) := by
  have q := suffix h a
  rw [delta,Nat.testBit_xor,←q.after t k,←q k,Nat.zero_add,same,start]

theorem positiveBit {u : Nat} (e : u≠0) : u.testBit u.log2=true := by
  have z := Nat.lt_log2_self (n:=u)
  rw [Nat.testBit_to_div_mod]
  have p : u/2^u.log2=1 := by
    apply Nat.div_eq_of_lt_le
    · rw [Nat.one_mul];exact Nat.log2_self_le e
    rw [Nat.pow_succ,Nat.mul_comm] at z
    exact z
  rw [p]
  rfl

theorem found (h : emptyEast x j) (p : delta x j a t≠0) :
    Mark x t (locate x j a t) := by
  let u := delta x j a t
  constructor
  · intro i l
    have k : u.log2+1≤(i-a).toNat := by unfold locate at l;unfold u;omega
    have v := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Nat.lt_log2_self (n:=u))
      (Nat.pow_le_pow_right (by decide) k))
    unfold u at v
    rw [bit h,show a+↑(i-a).toNat=i by omega] at v
    exact (show ∀d b : Bool,(d ^^ b)=false → d=b by decide) _ _ v
  have y := positiveBit p
  rw [bit h] at y
  exact (show ∀d b : Bool,(d ^^ b)=true → d=(!b) by decide) _ _ y

theorem complete (h : emptyEast x j) (e : Flow.Edge x m) (l : 0<t)
    (w : a≤m-2*↑t) : delta x j a t≠0 := by
  let k := (m-2*↑t-a).toNat
  have z : a+↑k=m-2*↑t := by unfold k;omega
  have f := bit h a t k
  rw [z,e.2 _ (by omega),Switch.Register.right,show m-2*↑t+↑t=m-↑t by omega,
    (Flow.edge e t).1] at f
  intro p
  rw [p,Nat.zero_testBit] at f
  contradiction

theorem Mark.unique (p : Mark x t i) (q : Mark x t o) : i=o := by
  rcases Int.lt_trichotomy i o with l|l|l
  · have z := q.diff
    rw [p.same o (by omega)] at z
    cases x o <;> simp_all
  · exact l
  have z := p.diff
  rw [q.same i (by omega)] at z
  cases x i <;> simp_all

theorem reference (h : Seed x j) {s : Nat} {q : Nat → Bridge.Point}
    (a : Ranks x s q) (k : Nat) : Mark x (pulse s k) (Bridge.marker (q k)) := by
  have v : East.Visit x (q k).tick (q k).slot (q k).side := a.ready _
  rw [←a.time]
  constructor
  · exact prefixCycle h v
  rw [East.blank h _ (by have := a.deep h k;omega)]
  exact v.gap.mark

theorem computed (h : Seed x j) {s : Nat} {q : Nat → Bridge.Point}
    (a : Ranks x s q) (k : Nat) :
    locate x j (-2*↑(pulse s k)) (pulse s k)=Bridge.marker (q k) :=
  (found h.east (complete h.east (edge h) (atTime a.clock k).1 (by omega))).unique
    (reference h a k)

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return.Spine
