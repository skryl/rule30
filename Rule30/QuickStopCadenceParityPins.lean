import Rule30.QuickStopCadenceParity

/-! The complete local reading uses two clock samples and at most five data samples. Each is covered by the first 36 row bits. -/
namespace Rule30.Quick.Stop.Free.Port.Cadence.Parity

variable {x : Row} {z u : Nat} {c : Cfg} {p : Phase}

theorem congruent {w v : Window}
    (e : ∀ t i, t≤4 → 1≤i → offset c.phase+t+i≤36 → w t i=v t i)
    (h : visible v c=true) : visible w c=true := by
  have b : offset c.phase≤6 := by unfold offset;split;omega;split <;> omega
  have r : clock w=clock v := by
    rw [clock,clock,e 0 3 (by omega) (by omega) (by omega),
      e 1 3 (by omega) (by omega) (by omega)]
  have a : clock v=c.phase := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp
    (Bool.and_eq_true _ _ |>.mp h).1).1
  have m : address w c.phase=address v c.phase ∧
      w 0 (sensor c.phase)=v 0 (sensor c.phase) := by
    simp only [address,sensor]
    unfold offset at e
    split
    · simp only [if_pos ‹c.phase=(0:Phase)›] at e
      constructor
      · rw [e 0 30 (by omega) (by omega) (by omega),e 0 27 (by omega) (by omega) (by omega),
          e 1 27 (by omega) (by omega) (by omega),e 1 29 (by omega) (by omega) (by omega),
          e 4 30 (by omega) (by omega) (by omega)]
      exact e _ _ (by omega) (by omega) (by omega)
    next n =>
      simp only [if_neg n] at e
      split
      · simp only [if_pos ‹c.phase=(1:Phase)›] at e
        constructor
        · rw [e 0 27 (by omega) (by omega) (by omega),e 0 29 (by omega) (by omega) (by omega),
            e 1 29 (by omega) (by omega) (by omega),e 2 27 (by omega) (by omega) (by omega)]
        exact e _ _ (by omega) (by omega) (by omega)
      next q =>
        simp only [if_neg q] at e
        constructor
        · rw [e 0 29 (by omega) (by omega) (by omega),e 0 30 (by omega) (by omega) (by omega),
            e 2 30 (by omega) (by omega) (by omega),e 3 30 (by omega) (by omega) (by omega)]
        exact e _ _ (by omega) (by omega) (by omega)
  simp only [visible,tape,head,r,a,m] at h ⊢
  exact h

theorem sampled (p : Triplet.Ready x) (v : Upper x 36 z)
    (h : visible (packed z (offset c.phase)) c=true) :
    visible (scan x (offset c.phase)) c=true := by
  apply congruent _ h
  intro t i d l m
  have go (j : Nat) (q : j≤11) : Upper (run x j) (36-j) (forward z j) := by
    induction j with
    | zero => exact v
    | succ j ih =>
      have s := ih (by omega)
      rw [show 36-j=36-(j+1)+1 by omega] at s
      have g := s.step
      rw [p.clock q] at g
      exact g
  have b : offset c.phase≤6 := by unfold offset;split;omega;split <;> omega
  unfold scan packed
  have y := go (offset c.phase+t) (by omega) (i-1) (by omega)
  rw [show (1:Int)+↑(i-1:Nat)=↑i by omega] at y
  exact y

end Rule30.Quick.Stop.Free.Port.Cadence.Parity
