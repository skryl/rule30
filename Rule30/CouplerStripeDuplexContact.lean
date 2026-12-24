import Rule30.CouplerStripeDuplexFuel

/-! A fixed ray reports the first live address. Every earlier tick
after the six-tick initialization is silent, including ticks between
two decrements. -/
namespace Rule30.WriteChain.Duplex
open Strip Halo
open Rule30.Coupler
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def signal (x : Row) (t : Nat) := run x t (↑t+10)
def date (k : Nat) := 6+6*k
def head (k : Nat) := 6+3*k

def Ready (x : Row) (i : Nat) (s : Bits) :=
  Mark x i s.1 true ∧ x (2*↑i+5)=(!s.1) ∧ x (2*↑i+6)=value s

variable {x : Row} {i n : Nat} {s : Bits}

theorem Fuel.received (h : Fuel x i 0 s) : Ready x i s := by
  have g := point.bounds i 0 s
  have p : x (2*↑i+3)=s.1 ∧ x (2*↑i+4)=true ∧
      x (2*↑i+5)=(!s.1) ∧ x (2*↑i+6)=value s := by
    rw [h.body _ (by omega) (by omega),h.body _ (by omega) (by omega),
      h.body _ (by omega) (by omega),h.body _ (by omega) (by omega)]
    rcases s with ⟨a,b⟩
    cases a <;> cases b <;> simp [point,front,startAt,value] <;> omega
  exact ⟨⟨h.west,h.zero _ (by omega) (by omega),h.zero _ (by omega) (by omega),
    p.1,p.2.1⟩,p.2.2⟩

theorem Fuel.later (h : Fuel x i n s) {k : Nat} (l : k≤n) :
    Fuel (run x (2*k)) (i+k) (n-k) s := by
  induction k with
  | zero => exact h
  | succ k ih =>
    have a := ih (by omega)
    rw [show n-k=n-(k+1)+1 by omega] at a
    rw [Nat.mul_succ,run_add]
    exact a.next

theorem Fuel.silent (h : Fuel x i n s) (u : Nat) (l : u<2*n) :
    run x u (2*↑i+4+↑u)=false := by
  let k := u/2
  have b : k<n := by unfold k;omega
  have a := h.later (Nat.le_of_lt b)
  rw [show n-k=n-k-1+1 by omega] at a
  rcases show u=2*k ∨ u=2*k+1 by unfold k;omega with e|e
  · rw [e,show (2:Int)*↑i+4+↑(2*k:Nat)=2*↑(i+k:Nat)+4 by omega]
    exact a.wait.2.1
  rw [e,show (2:Int)*↑i+4+↑(2*k+1:Nat)=2*↑(i+k:Nat)+5 by omega]
  exact a.wait.2.2

theorem Fuel.done (h : Fuel x 6 (3*n) s) :
    Ready (run x (6*n)) (head n) s := by
  have u := h.later (Nat.le_refl _)
  rw [Nat.sub_self,show 2*(3*n)=6*n by omega] at u
  exact u.received

def Report (x : Row) (t : Nat) := 6≤t ∧ signal x t=true ∧ ∀u,6≤u → u<t → signal x u=false

theorem Report.unique {x : Row} {t u : Nat} (h : Report x t) (g : Report x u) : t=u := by
  rcases Nat.lt_trichotomy t u with l|l|l
  · exact False.elim (Bool.false_ne_true ((g.2.2 _ h.1 l).symm.trans h.2.1))
  · exact l
  exact False.elim (Bool.false_ne_true ((h.2.2 _ g.1 l).symm.trans g.2.1))

theorem contact (h : Fuel (run x 6) 6 (3*n) s) :
    Report x (date n) ∧ Ready (run x (date n)) (head n) s := by
  have u := h.done
  rw [←run_add] at u
  refine ⟨⟨by unfold date;omega,?_,?_⟩,u⟩
  · rw [signal,show (↑(date n):Int)+10=2*↑(head n)+4 by unfold date head;omega]
    exact u.1.2.2.2.2
  intro j p q
  have z := h.silent (j-6) (by unfold date at q;omega)
  rw [←run_add,show 6+(j-6)=j by omega,
    show (2:Int)*↑(6:Nat)+4+↑(j-6:Nat)=↑j+10 by omega] at z
  exact z

end Rule30.WriteChain.Duplex
