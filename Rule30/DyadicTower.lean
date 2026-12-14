import Rule30.SwitchChain

/-!
A hierarchy of storage rays. The return time at each next ray
doubles. The ray at level i changes on the i-th return while all
higher coordinates agree. All observations refer to ordinary
Rule 30 spacetime, including observations with arbitrary delays.
-/
namespace Rule30.Dyadic
open Diagonal.Packets
open Ground (right)

def Above (r q : Row) (i : Int) := ∀ j>i, r j=q j

structure Top (r q : Row) (i : Int) : Prop where
  above : Above r q i
  different : r i=(!q i)

variable {r q : Row} {i : Int}

theorem Above.future (h : Above r q i) (t : Nat) :
    Above (right r t) (right q t) i :=
  fun _ _ => Spatial.cone (fun _ _ => h _ (by omega))

theorem Above.drive (h : Above r q i) (t : Nat) :
    (right r t i ^^ r i) = (right q t i ^^ q i) := by
  induction t with
  | zero => simp [right,run]
  | succ t ih =>
    rw [Ground.step,Ground.step,h.future t (i+1) (by omega),h.future t (i+2) (by omega)]
    unfold localRule
    rw [Bool.xor_right_comm,ih,Bool.xor_right_comm]

theorem Top.future (h : Top r q i) (t : Nat) :
    Top (right r t) (right q t) i := by
  refine ⟨h.above.future t,?_⟩
  have e := h.above.drive t
  rw [h.different] at e
  exact (show ∀ a b c : Bool, (a ^^ !c)=(b ^^ c) → a=(!b) by decide) _ _ _ e

structure Tower where
  seed : Row
  stride : Nat
  pos : 0<stride
  loc : Nat → Int
  edge : ∀ n, Top (right seed (stride*2^n)) seed (loc n)

namespace Tower
variable (c : Tower)

def state (m : Nat) := right c.seed (c.stride*m)
def period (i : Nat) := c.stride*2^i

theorem zero : c.state 0=c.seed := by
  funext j;simp [state,right,run]

theorem step (m k : Nat) : right (c.state m) (c.stride*k) = c.state (m+k) := by
  rw [state,← Ground.add,← Nat.mul_add,state]

theorem lift (m i : Nat) :
    Top (c.state (m+2^i)) (c.state m) (c.loc i) := by
  have h := (c.edge i).future (c.stride*m)
  rw [← Ground.add,Nat.add_comm,← Nat.mul_add] at h
  exact h

theorem falls (i : Nat) : c.loc (i+1)<c.loc i := by
  have a := c.lift 0 i
  rw [Nat.zero_add,c.zero] at a
  have b := c.lift (2^i) i
  rw [← Nat.mul_two,← Nat.pow_succ] at b
  by_cases lt : c.loc i < c.loc (i+1)
  · have f := (b.above _ lt).trans (a.above _ lt)
    change right c.seed (c.stride*2^(i+1)) _ = _ at f
    rw [(c.edge _).different] at f
    cases c.seed (c.loc (i+1)) <;> simp_all
  by_cases e : c.loc (i+1)=c.loc i
  · have f := (c.edge (i+1)).different
    rw [e] at f
    change c.state (2^(i+1)) (c.loc i)=_ at f
    rw [b.different,a.different,Bool.not_not] at f
    cases c.seed (c.loc i) <;> simp_all
  omega

theorem order {i j : Nat} (lt : i<j) : c.loc j<c.loc i := by
  induction j with
  | zero => omega
  | succ j ih =>
    have h := c.falls j
    by_cases e : i=j
    · rwa [e]
    exact Int.lt_trans h (ih (by omega))

theorem bound (i : Nat) : c.loc i≤c.loc 0-i := by
  induction i with
  | zero => simp
  | succ i ih => have := c.falls i;omega

theorem repeats (m i n : Nat) :
    Above (c.state (m+2^i*n)) (c.state m) (c.loc i) := by
  induction n with
  | zero => simp [Above]
  | succ n ih =>
    intro j hj
    rw [Nat.mul_succ,← Nat.add_assoc,(c.lift _ _).above j hj,ih _ hj]

theorem mod_phase (m i : Nat) : Above (c.state m) (c.state (m%2^i)) (c.loc i) := by
  have h := c.repeats (m%2^i) i (m/2^i)
  rwa [Nat.mod_add_div] at h

/-- Begin at the m-th checkpoint and keep every 2^i-th checkpoint. -/
def focus (m i : Nat) : Tower where
  seed := c.state m
  stride := c.period i
  pos := Nat.mul_pos c.pos (Nat.pow_pos (by decide))
  loc := fun j => c.loc (i+j)
  edge := by
    intro j
    rw [period,Nat.mul_assoc,← Nat.pow_add,c.step]
    exact c.lift _ _

theorem focused (m i k : Nat) :
    (c.focus m i).state k=c.state (m+2^i*k) := by
  change right (c.state m) (c.period i*k)=_
  rw [period,Nat.mul_assoc,c.step]

end Tower
end Rule30.Dyadic
