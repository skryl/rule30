import Rule30.CouplerEchoPacket

/-! A sparse one-column test with eight specified bits in 37 ticks.
Read 1000 twice, with starts separated by 33. Matching the whole
literal word gives the same first date. -/
namespace Rule30.Coupler.Echo
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open QueueVeto.Contact

def Dip (x : Row) (s : Nat) :=
  run x s 0=true ∧ ∀j<3, run x (s+1+j) 0=false

def twice (x : Row) (t : Nat) := 36≤t ∧ Dip x (t-36) ∧ Dip x (t-3)

def literal (x : Row) (t : Nat) :=
  36≤t ∧ ∀j<37, run x (t-36+j) 0=word.testBit j

def Approach (x : Row) (T : Nat) := ∀ s, Dip x s → T≤s+34

variable {x y : Row} {T k p t s : Nat}

theorem includes (h : literal x t) : twice x t := by
  obtain ⟨l,g⟩ := h
  refine ⟨l,⟨?_,?_⟩,?_,?_⟩
  · exact (g 0 (by decide)).trans (by decide)
  · intro i j
    rw [Nat.add_assoc,g _ (by omega)]
    rcases show i=0 ∨ i=1 ∨ i=2 by omega with rfl|rfl|rfl <;> decide
  · rw [show t-3=t-36+33 by omega,g _ (by decide)];decide
  intro i j
  rw [show t-3+1+i=t-36+(34+i) by omega,g _ (by omega)]
  rcases show i=0 ∨ i=1 ∨ i=2 by omega with rfl|rfl|rfl <;> decide

private theorem prohibited (u : Nat) :
    ¬∀j<3, clock (u+j)=false := by
  have check : ∀ p : Fin 13, ¬∀ j : Fin 3, clock (p.val+j.val)=false := by decide
  intro h
  apply check ⟨u%13,by omega⟩
  intro j
  simpa only [clock,show (u%13+j.val)%13=(u+j.val)%13 by omega] using h j.val j.isLt

theorem approach {e : Nat} (a : ∀ u<e, run x u 0=false)
    (b : ∀ u, e≤u → u+31<T → run x u 0=clock (p+(u-e))) : Approach x T := by
  intro u h
  have c : e≤u := Nat.le_of_not_gt fun f => Bool.false_ne_true ((a u f).symm.trans h.1)
  apply Nat.le_of_not_gt
  intro g
  refine prohibited (p+(u+1-e)) fun i l => ?_
  rw [Nat.add_assoc,show u+1-e+i=u+1+i-e by omega,←b _ (by omega) (by omega)]
  exact h.2 i l

private theorem stable (m : Dip x s) (l : T≤s+1) (r : s+3≤T+k)
    (g : ∀i≤k, run x (T+i) 0=clock (p+i)) : False := by
  refine prohibited (p+(s+1-T)) fun j h => ?_
  rw [Nat.add_assoc,←g _ (by omega),show T+(s+1-T+j)=s+1+j by omega]
  exact m.2 j h

theorem earlier (a : Approach x T) (m : twice x t) (z : 34≤k)
    (g : ∀i≤k, run x (T+i) 0=clock (p+i)) : T+k+34≤t := by
  obtain ⟨l,h,r⟩ := m
  have v := a _ h
  by_cases d : T≤t-36+1
  · exact Nat.le_of_not_gt fun e => stable h d (by omega) g
  exact False.elim (stable r (by omega) (by omega) g)

theorem first (a : Approach x T) (h : trace y 0 p k) (m : Pulse (run y k) 0)
    (z : 34≤k) (f : (p+k)%13=11)
    (g : ∀u≤k+34, run x (T+u) 0=run y u 0) :
    Onset (twice x) (T+k+34) ∧ Onset (literal x) (T+k+34) := by
  have l : literal x (T+k+34) := by
    refine ⟨by omega,fun i r => ?_⟩
    rw [show T+k+34-36+i=T+(k-2+i) by omega,g _ (by omega)]
    exact mark h m (by omega) f i r
  have e : ∀ t<T+k+34, ¬twice x t := by
    intro t r w
    apply Nat.not_le_of_gt r
    apply earlier (p:=p) a w z
    intro i u
    rw [g _ (by omega)]
    rcases Nat.eq_or_lt_of_le u with rfl|v
    · exact h.2.current
    exact (h.1 i v).1.current
  exact ⟨⟨includes l,e⟩,l,fun i r u => e i r (includes u)⟩

theorem never (a : Approach x T) (l : Lower (run x T) 0 p)
    (q : Off (run x T) 0) (t : Nat) : ¬twice x t ∧ ¬literal x t := by
  have f : ¬twice x t := by
    intro g
    have v := earlier (k:=t+34) (p:=p) a g (by omega) (by
      intro i _
      rw [run_add]
      exact (rhythm l i (fun j _ => by simpa using q 0 j)).current)
    omega
  exact ⟨f,fun u => f (includes u)⟩

end Rule30.Coupler.Echo
