import Rule30.TraceShiftReturn

/-!
At a cut a the input seen by all lower rays consists of just
two effective bits. The higher cell of the physical pair can be
hidden when its lower neighbor is high.
-/
namespace Rule30.TraceShift
open Ruler (frame)
open Quad.Glider.Courier (tick)

def port (x : Row) (a : Int) := (x (a+1), x (a+1) || x (a+2))

def Match (x : Row) (a : Int) (d t n : Nat) :=
  port (frame x (n+t)) a=port (frame x n) (a+d)

variable {x : Row} {a : Int} {d t n : Nat}

theorem Returns.step (h : Returns x a d t n) (e : Match x a d t n) :
    Returns x a d t (n+1) := by
  intro i hi
  rw [show n+1+t=n+t+1 by omega,Ruler.add _ (n+t),Ruler.add x n 1,tick,tick]
  have p := congrArg Prod.fst e
  have q := congrArg Prod.snd e
  simp only [port,show a+↑d+1=a+1+↑d by omega,show a+↑d+2=a+2+↑d by omega] at p q
  rw [show i+↑d+1=i+1+↑d by omega,show i+↑d+2=i+2+↑d by omega]
  unfold localRule
  rw [h i hi]
  by_cases u : i=a
  · subst i
    rw [q]
  rw [h _ (by omega)]
  by_cases v : i+2=a+1
  · rw [v,p]
  rw [h _ (by omega)]

theorem matched (h : Returns x a d t 0) (n : Nat)
    (m : ∀ k<n, Match x a d t k) : Returns x a d t n := by
  induction n with
  | zero => exact h
  | succ n ih => exact (ih (fun k l => m k (by omega))).step (m _ (by omega))

def copies (d t : Nat) := reach d t + d
def horizon (d t n : Nat) := n+copies d t*t

theorem clash {y : Row} (w : Together x y) (h : 0<d)
    (u : Returns x a d t 0) (v : Returns y a d t 0)
    {i : Int} (l : i≤a+d) (e : frame x n i≠frame y n i) :
    ∃ k<horizon d t n, ¬Match x a d t k ∨ ¬Match y a d t k := by
  apply Classical.byContradiction
  intro no
  have m (k : Nat) (l : k<horizon d t n) : Match x a d t k ∧ Match y a d t k :=
    ⟨Classical.byContradiction fun b => no ⟨k,l,Or.inl b⟩,
      Classical.byContradiction fun b => no ⟨k,l,Or.inr b⟩⟩
  have lt (k j : Nat) (l : k≤copies d t) (p : j<n+k*t) : j<horizon d t n :=
    Nat.lt_of_lt_of_le p (Nat.add_le_add_left (Nat.mul_le_mul_right t l) n)
  exact e (w.equal h i l (copies d t) (Nat.le_mul_of_pos_right _ h)
    (fun k l => matched u _ (fun j p => (m _ (lt k j l p)).1))
    (fun k l => matched v _ (fun j p => (m _ (lt k j l p)).2)))

end Rule30.TraceShift
