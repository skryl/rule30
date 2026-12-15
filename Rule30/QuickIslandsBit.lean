import Rule30.QuickIslandsApart

/-! The nearest cell carrying a new operand and its arrival
at site zero. Its index is independent of the operand value. -/
namespace Rule30.Quick.Islands
open Decade (Rail Schedule pairs pull rewind)

def Change (r s : Rail) (k : Nat) := Near r s k ∧ r k≠s k

variable {r s : Rail} {k : Nat}

theorem Change.pull (h : Change r s k) (p : Decade.Pair) :
    Change (pull r p) (pull s p) (k+1) := by
  have a (i : Nat) (l : i≤k) : pairs r p i=pairs s p i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [pairs,pairs,h.1 i l,ih (by omega)]
  refine ⟨h.1.more _,?_⟩
  unfold Decade.pull
  rw [pairs,pairs,a _ (by omega)]
  simpa [Decade.push,localRule] using h.2

theorem Change.later (h : Change r s k) (f : Schedule) (t n : Nat) :
    Change (rewind r f t n) (rewind s f t n) (k+n) := by
  induction n generalizing t with
  | zero => exact h
  | succ n ih => exact (ih (t+1)).pull (f t)

theorem Change.block (h : Change r s k) (o : Op) :
    Change (o.west r) (o.west s) (k+240) := by
  rw [Op.west,Op.west,before,before,span]
  exact h.later _ _ _

private theorem diff (n t : Nat) (l : n+t=11) (p q : Nat) :
    Change (rewind r switch t (p+1+n)) (rewind s rest t (q+1+n)) n := by
  induction n generalizing t with
  | zero =>
    rw [show t=11 by omega]
    have a : (switch 11).1≠(rest 11).1 := by decide
    exact ⟨fun i h => False.elim (by omega),a⟩
  | succ n ih =>
    have a : ∀ i : Fin 11,switch i.val=rest i.val := by decide +kernel
    have e : switch t=rest t := a ⟨t,by omega⟩
    rw [Nat.add_succ (p+1) n,Nat.add_succ (q+1) n]
    simp only [rewind,e]
    exact (ih (t+1) (by omega)).pull _

theorem first (b c : Bool) :
    Change ((Op.mk true b).west r) ((Op.mk false c).west s) 11 := by
  simp only [Op.west,phase,together,start,if_true,Bool.false_eq_true,if_false,
    changeBit,idle,pair]
  exact diff 11 0 rfl 33 3

theorem on_line (P Q : Plan) (i k : Nat)
    (same : ∀ j,i≤j → j<i+k → P j=Q j)
    (p : (P (i+k)).first=true) (q : (Q (i+k)).first=false) :
    Change (rail P i) (rail Q i) (240*k+11) := by
  induction k generalizing i with
  | zero =>
    rw [Nat.add_zero] at p q
    rw [unroll P,unroll Q]
    have a : P i=⟨true,(P i).second⟩ := by rw [←p]
    have b : Q i=⟨false,(Q i).second⟩ := by rw [←q]
    rw [a,b]
    exact first (P i).second (Q i).second
  | succ k ih =>
    rw [unroll P,unroll Q,same _ (by omega) (by omega),
      show 240*(k+1)+11=240*k+11+240 by omega]
    rw [show i+(k+1)=i+1+k by omega] at p q
    exact (ih (i+1) (by intro j a b; exact same _ (by omega) (by omega)) p q).block _

theorem arrival {u : Row} {P : Plan} {v : Bool} (h : State (rail P 0) v u) (k : Nat) :
    run u (240*k+11) 0=(!(P k).first) := by
  obtain ⟨x,g,e⟩ := at_slot h k
  rw [run_add,e,unroll,Op.west,phase,together,start]
  cases a : (P k).first
  · simp only [Bool.false_eq_true,if_false,idle,pair,together]
    exact (rest_quiet g).legal.pin _ 11 (by decide)
  · simp only [if_true,changeBit,together]
    exact (switch_quiet g).legal.pin _ 11 (by decide)

end Rule30.Quick.Islands
