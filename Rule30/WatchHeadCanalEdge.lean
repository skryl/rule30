import Rule30.WatchHeadCanalAgeWrites
import Rule30.WatchHeadCanalReach

/-! Right-bounded rows have a unique right-bounded past.
Equality above a site can likewise be read backwards on a
right-moving ray. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Edge
open Ruler (frame)

def Finite (x : Row) := ∃ a, ∀ i>a, x i=false
def blank : Row := fun _ => false
def rewind (x : Row) (r : Int) (t : Nat) := Latch.fit blank t r x

variable {x y : Row} {a r : Int} {t : Nat}

theorem Finite.run (h : Finite x) (k : Nat) : Finite (Rule30.run x k) := by
  obtain ⟨m,l⟩ := h
  refine ⟨m+↑k,?_⟩
  induction k with
  | zero => simpa [Rule30.run] using l
  | succ k ih =>
    intro i hi
    rw [Rule30.run,Rule30.step,ih _ (by omega),ih _ (by omega),ih _ (by omega)]
    rfl

theorem Finite.frame (h : Finite x) (k : Nat) : Finite (Ruler.frame x k) := by
  obtain ⟨m,l⟩ := h.run k
  exact ⟨m-↑k,fun i hi => l _ (by omega)⟩

theorem Finite.agree (h : Finite x) (g : Finite y) : ∃ b, ∀ i>b, x i=y i := by
  obtain ⟨m,l⟩ := h
  obtain ⟨n,q⟩ := g
  exact ⟨max m n,fun _ u => (l _ (by omega)).trans (q _ (by omega)).symm⟩

theorem unique (h : Finite x) (g : Finite y) (q : run x t=run y t) : x=y := by
  obtain ⟨_,l⟩ := h.agree g
  exact Classical.byContradiction fun e => run_ne_of_bounded e l t q

theorem previous (h : Finite x) (g : Finite y)
    (q : ∀ i≥a, frame x t i=frame y t i) : ∀ i≥a, x i=y i := by
  intro i hi
  apply Classical.byContradiction
  intro e
  obtain ⟨_,l⟩ := h.agree g
  obtain ⟨j,p⟩ := exists_rightmost (fun f => e (congrFun f i)) l
  have z : i≤j := Int.le_of_not_gt fun u => e (p.2 _ u)
  exact (Ruler.front p t).1 (q _ (by omega))

theorem bounded {z : Nat} (h : Fast.Top x a z) : Finite x := by
  refine ⟨a+↑z,?_⟩
  intro i hi
  obtain ⟨j,rfl⟩ : ∃ j : Nat, i=a+↑j := ⟨(i-a).toNat,by omega⟩
  rw [h]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le Nat.lt_two_pow_self
    (Nat.pow_le_pow_right (by decide) (by omega)))

theorem recoverTop {z : Nat} (h : Finite x)
    (q : Fast.Top (frame x t) a (Watched.Control.Motion.Vault.Ray.walk z t)) :
    Fast.Top x a z := by
  let y := lay (a-1) 0 z
  have e : Fast.Top y a z := by
    have u : Fast.Top y (a-1+1) z := upper _ _ _
    rwa [Int.sub_add_cancel] at u
  have p : ∀ i≥a, frame x t i=frame y t i := by
    intro i hi
    obtain ⟨j,rfl⟩ : ∃ j : Nat, i=a+↑j := ⟨(i-a).toNat,by omega⟩
    exact (q j).trans (e.run t j).symm
  intro j
  rw [previous h (bounded e) p _ (by omega),e]

private theorem still (u : Nat) : run blank u=blank := by
  induction u with
  | zero => rfl
  | succ u ih => rw [run,ih];rfl

theorem restored (h : ∀ i>r, x i=false) (t : Nat) :
    run (rewind x r t) t=x ∧
      ∀ u≤t, ∀ i>r-↑t+↑u, run (rewind x r t) u i=false := by
  obtain ⟨p,q⟩ := Latch.fitted blank t r x
  refine ⟨p.trans ?_,?_⟩
  · funext i
    change (if i≤r then x i else run blank t i)=_
    by_cases l : i≤r
    · rw [if_pos l]
    rw [if_neg l,still,h i (by omega)];rfl
  intro u hu i l
  rw [rewind,q _ hu _ l,still];rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Edge
