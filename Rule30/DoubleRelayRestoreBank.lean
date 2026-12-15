import Rule30.DoubleRelayRestore

/-!
A staggered binary word. At four successive sample times each raw ray
goes through two debit and restoration pairs. The packet after the last
digit tests zero. The ordinary trajectory is a single Rule 30 orbit.
-/
namespace Rule30.Two.SignedRelay.Restore
open Routing.Op

abbrev Trace := Nat → Row
def tail (z : Trace) : Trace := fun t i => z (11+t) (i-7)
def sample (z : Trace) (t : Nat) := z t (t-1)
def amount (z : Trace) (t : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => (sample z t).toNat+2*amount (tail z) t k
def terminal (z : Trace) (k : Nat) : Row := fun i => z (11*k) (i-7*k)
def tape (a : Nat) : Nat → Row → Row
  | 0,y => y
  | k+1,y => (digit (bit a)).load (tape (a/2) k y)
def Armed (x : Row) (a k : Nat) (y : Row) (q : Bool) :=
  LeftEq x (tape a k y) ∧ Signal x q
def flag (q : Bool) (a : Nat) := q && decide (a=0)

structure Done (z : Trace) (a k : Nat) (y : Row) (q : Bool) : Prop where
  debit : amount z 4 k + q.toNat=a+2^k*(flag q a).toNat
  value : amount z 5 k=a
  base : LeftEq (terminal z k) y
  packet : Signal (terminal z k) (flag q a)

theorem tailRun (x : Row) : tail (run x)=run (next x) := by
  funext t i
  unfold tail next
  rw [Recurrent.translate,run_add]

theorem terminalStep (z : Trace) (k : Nat) : terminal z (k+1)=terminal (tail z) k := by
  funext i
  unfold terminal tail
  congr 1 <;> omega

theorem Signal.raw {x : Row} {q : Bool} (s : Signal x q) : x 3=q :=
  (s 3 (by decide)).symm.trans (by cases q <;> rfl)

variable {x y : Row} {a k : Nat} {q : Bool} {z : Trace}

private theorem carry (q : Bool) (a : Nat) :
    flag (borrow q (bit a)) (a/2)=flag q a := by
  by_cases h : a%2=1 <;> by_cases e : a/2=0 <;>
    simp [bit,borrow,flag,h,e,show (a=0) ↔ (a%2≠1 ∧ a/2=0) by omega]

private theorem unit (d q : Bool) :
    (d ^^ q).toNat+q.toNat=d.toNat+2*(borrow q d).toNat := by
  cases d <;> cases q <;> decide

theorem Done.extend (h : Done (tail z) (a/2) k y (borrow q (bit a)))
    (u : sample z 4=(bit a ^^ q)) (v : sample z 5=bit a) :
    Done z a (k+1) y q := by
  obtain ⟨d,w,b,p⟩ := h
  rw [carry] at d p
  refine ⟨?_,?_,by rw [terminalStep];exact b,by rw [terminalStep];exact p⟩
  · have f := unit (bit a) q
    have g := SignedRelay.split a
    rw [amount,u,Nat.pow_succ,Nat.mul_comm (2^k),Nat.mul_assoc]
    omega
  · rw [amount,v,w]
    exact SignedRelay.split a

theorem Armed.first (h : Armed x a (k+1) y q) :
    ray 0 x=bit a ∧ ray 2 x=(bit a ^^ q) ∧ ray 3 x=bit a ∧
    ray 4 x=(bit a ^^ q) ∧ ray 5 x=bit a ∧
    Armed (next x) (a/2) k y (borrow q (bit a)) := by
  have w := advance (e:=.plain) (d:=bit a) (y:=tape (a/2) k y) h.1 h.2 (by intro e;cases e)
  rw [ordinary _ 4 (by decide),ordinary _ 5 (by decide),ordinary _ 11 (by decide),
    arrived,origin,origin,show Cut.plain.effective (bit a)=bit a by simp [Cut.effective,Cut.change]] at w
  exact w

theorem Armed.run (h : Armed x a k y q) (l : a<2^k) :
    amount (Rule30.run x) 0 k=a ∧
    amount (Rule30.run x) 2 k=amount (Rule30.run x) 4 k ∧
    amount (Rule30.run x) 3 k=a ∧ Done (Rule30.run x) a k y q := by
  induction k generalizing x a q with
  | zero =>
    have u : a=0 := by rw [Nat.pow_zero] at l;omega
    subst a
    have t : terminal (Rule30.run x) 0=x := by funext i;simp [terminal,Rule30.run]
    refine ⟨rfl,rfl,rfl,by simp [amount,flag],rfl,?_,?_⟩
    · rw [t];exact h.1
    · rw [t,show flag q 0=q by simp [flag]];exact h.2
  | succ k ih =>
    obtain ⟨o,r,s,u,v,f⟩ := h.first
    rw [Nat.pow_succ] at l
    obtain ⟨b,p,w,g⟩ := ih f ((Nat.div_lt_iff_lt_mul (by decide)).mpr l)
    refine ⟨?_,?_,?_,Done.extend (by rw [tailRun];exact g) u v⟩
    · rw [amount,tailRun,b,show sample (Rule30.run x) 0=bit a from o]
      exact SignedRelay.split a
    · rw [amount,amount,tailRun,p,show sample (Rule30.run x) 2=sample (Rule30.run x) 4 from r.trans u.symm]
    · rw [amount,tailRun,w,show sample (Rule30.run x) 3=bit a from s]
      exact SignedRelay.split a

end Rule30.Two.SignedRelay.Restore
