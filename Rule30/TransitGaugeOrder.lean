import Rule30.TransitGaugeClass

/-!
The pair 01 at sites −1 and 0 occurs exactly when the left
count exceeds the right count by at least two. Equivalently,
a single cell is high on two consecutive ticks.
-/
namespace Rule30.Transit.Gauge

def order : Detector := ⟨-1,[false,true],by decide⟩

def Rail (x : Row) := ∀ j<0, x j=west 0 j

variable {x : Row} {m n : Nat}

theorem order.raw : order.fires x ↔ x (-1)=false ∧ x 0=true := by
  constructor
  · exact fun h => ⟨h ⟨0,by decide⟩,h ⟨1,by decide⟩⟩
  intro h i
  have q : i.val<2 := i.isLt
  have e : i=⟨0,by decide⟩ ∨ i=⟨1,by decide⟩ := by
    have g : i.val=0 ∨ i.val=1 := by omega
    exact g.imp Fin.ext Fin.ext
  rcases e with rfl|rfl
  · exact h.1
  exact h.2

theorem order.temporal :
    order.fires x ↔ x 0=true ∧ step x 0=true := by
  rw [order.raw,step,localRule,show (0:Int)-1= -1 by decide]
  cases x (-1) <;> cases x 0 <;> simp

theorem Rail.active (h : Rail x) : x (-1)=true :=
  (h _ (by decide)).trans (by decide)

theorem Rail.low (h : Rail x) : ¬order.fires x := by
  rw [order.raw,h.active]
  simp

theorem Rail.next (h : Rail x) : Rail (step x) := by
  intro j hj
  by_cases e : j= -1
  · rw [e,step,h.active,localRule,Bool.true_or,h _ (by decide)]
    rfl
  have a : Holds (seed 0 0 x) 0 0 := installed _ _ _
  have g := a.left_step j hj
  rw [step,a.left _ (by omega),a.left _ (by omega),a.left _ (by omega)] at g
  rw [step,h _ (by omega),h _ (by omega),h _ (by omega)]
  exact g

theorem Rail.forever (h : Rail x) (t : Nat) : Rail (run x t) := by
  induction t with
  | zero => exact h
  | succ t ih => exact ih.next

theorem Holds.no_order (h : Holds x m n) (u : m≤n+1) :
    ¬order.eventually x := by
  rintro ⟨t,hit⟩
  let d := min m n
  by_cases e : t≤d
  · have g := h.before t (by omega) (by omega)
    rw [order.raw,g.left.center] at hit
    exact Bool.false_ne_true hit.2
  have g := h.before d (by omega) (by omega)
  have a : Rail (run x (d+1)) := by
    intro j hj
    have s := g.left_step j hj
    rw [show m-d-1=0 by omega] at s
    exact s
  rw [show t=d+1+(t-(d+1)) by omega,run_add] at hit
  exact (a.forever _).low hit

theorem Holds.first_order (h : Holds x m n) (u : n+2≤m) :
    order.fires (run x (n+1)) ∧ ∀ t≤n, ¬order.fires (run x t) := by
  have g := h.before n (by omega) (by omega)
  constructor
  · rw [order.raw,run,g.left_step _ (by decide),g.output,
      decide_eq_false (show ¬m-n=0 by omega),decide_eq_true (show n-n=0 by omega)]
    refine ⟨?_,rfl⟩
    rw [west,decide_eq_false (by omega)]
  intro t ht
  rw [order.raw,(h.before t (by omega) ht).left.center]
  simp

theorem Holds.compare (h : Holds x m n) :
    order.eventually x ↔ n+2≤m := by
  constructor
  · exact fun hit => Nat.le_of_not_gt fun lt => h.no_order (by omega) hit
  exact fun k => ⟨_,(h.first_order k).1⟩

theorem threshold (m n : Nat) (z : Row) :
    (∃ t, run (seed m n z) t 0=true ∧ run (seed m n z) (t+1) 0=true) ↔ n+2≤m := by
  rw [←(installed m n z).compare,Detector.eventually]
  simp only [order.temporal,run]

end Rule30.Transit.Gauge
