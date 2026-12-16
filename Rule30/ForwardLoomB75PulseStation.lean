import Rule30.ForwardLoomB75PulseMaps

namespace Rule30.ForwardLoom.B75.Pulse
set_option Elab.async false

def Ready (x : Row) := West x 0 ∧ admitted (packet x)
def Stage (x : Row) (p : Bool) (k : Nat) := West x k ∧ valid p k (packet x)

variable {x : Row} {p : Bool} {k : Nat}

theorem Stage.endValue (h : Stage x p 7) : x 1=false ∧ x 2=(!p) := by
  rw [←low x,←nextBit x]
  exact sample p ⟨_,bound x⟩ h.2

theorem Stage.next (h : Stage x p k) (e : k<8) : Stage (step x) p (k+1) := by
  have a := h.1 0
  simp only [Int.natCast_zero,Int.neg_zero,head] at a
  constructor
  · apply h.1.step
    intro l
    rw [show k=7 by omega] at h
    exact h.endValue.1
  rw [change,a]
  exact closed p ⟨k,e⟩ ⟨_,bound x⟩ (x 6) h.2

theorem Ready.through (h : Ready x) (k : Nat) (g : k≤8) :
    Stage (run x k) (event (packet x)) k := by
  induction k with
  | zero => exact h
  | succ k ih => exact (ih (by omega)).next (by omega)

theorem Ready.again (h : Ready x) : Ready (run x 8) := by
  have z := h.through 8 (Nat.le_refl _)
  exact ⟨z.1,ends _ ⟨_,bound _⟩ z.2⟩

theorem Ready.laps (h : Ready x) (k : Nat) : Ready (run x (8*k)) := by
  induction k with
  | zero => exact h
  | succ k ih => rw [Nat.mul_succ,run_add];exact ih.again

def high (x : Row) (j : Nat) := packet (run x (8*j))=19
def pop (x : Row) := x 0=false ∧ x 1=false ∧ x 2=false

theorem stage_packet (h : Stage x p k) (l : k<8) :
    packet x=19 ↔ k=0 ∧ p=true :=
  unique p ⟨_,l⟩ ⟨_,bound _⟩ h.2

theorem stage_pop (h : Stage x p k) (l : k<8) : pop x ↔ k=7 ∧ p=true := by
  have a := h.1 0
  simp only [Int.natCast_zero,Int.neg_zero,head,clock] at a
  by_cases z : k=7
  · subst k
    rw [pop,a,h.endValue.1,h.endValue.2]
    simp
  rw [pop,a,decide_eq_true (by omega)]
  simp [z]

theorem Ready.traffic (h : Ready x) (j k : Nat) (l : k<8) :
    (packet (run x (8*j+k))=19 ↔ k=0 ∧ high x j) ∧
    (pop (run x (8*j+k)) ↔ k=7 ∧ high x j) := by
  rw [run_add]
  have a := (h.laps j).through k (by omega)
  rw [stage_packet a l,stage_pop a l]
  simp [event,high]

theorem Ready.exact (h : Ready x) (t : Nat) :
    pop (run x t) ↔ ∃j,t=8*j+7 ∧ high x j := by
  have a := (h.traffic (t/8) (t%8) (by omega)).2
  rw [Nat.div_add_mod] at a
  rw [a]
  constructor
  · rintro ⟨g,b⟩
    exact ⟨t/8,by omega,b⟩
  rintro ⟨j,g,b⟩
  rw [show t/8=j by omega]
  exact ⟨by omega,b⟩

theorem Ready.packet (h : Ready x) (t : Nat) :
    Pulse.packet (run x t)=19 ↔ pop (run x (t+7)) := by
  have a := (h.traffic (t/8) (t%8) (by omega)).1
  rw [Nat.div_add_mod] at a
  rw [a,h.exact]
  constructor
  · rintro ⟨g,b⟩
    exact ⟨t/8,by omega,b⟩
  rintro ⟨j,g,b⟩
  rw [show t/8=j by omega]
  exact ⟨by omega,b⟩

end Rule30.ForwardLoom.B75.Pulse
