import Rule30.WatchHeadRefundScan

/-!
After release of slot i, every higher slot stays fixed during *all*
intervening blocks, through and including the next allocation of i.
In particular all initially arbitrary data above the original frontier
survive the entire interval.
-/
namespace Rule30.HeadRefund
open HeadSlots (State free)

variable {n i j k : Nat} {s : State}

private theorem small {q m d : Nat}
    (e : State.Valid s n) (a : s.phase=2^(i+1)*m+q) (p : 0<q) (l : q≤2^i)
    (f : s.gap=d) : d≤i := by
  by_cases h : i<d
  · have v : 2^(i+1) ∣ s.phase := by
      obtain ⟨b,g⟩ := e.factor
      rw [g,f]
      exact Nat.dvd_trans (Nat.pow_dvd_pow 2 h) (Nat.dvd_mul_right _ _)
    rw [a] at v
    have u := (Nat.dvd_add_iff_right (Nat.dvd_mul_right _ _)).2 v
    have g := Nat.le_of_dvd p u
    rw [Nat.pow_succ] at g
    omega
  omega

private theorem protectedBit (h : Valid n s) (e : s.gap=0) (l : i<free s.slots)
    {q : Nat} (p : 0<q) (b : q≤2^i) (d : i<k) :
    (visit s (q+1)).slots.testBit k=(turn (turn s)).slots.testBit k := by
  obtain ⟨m,f⟩ := HeadSlots.index s.slots
  obtain ⟨a,g⟩ := Nat.exists_eq_add_of_le (show i+1≤free s.slots from l)
  let w := 2^a*(2*m+1)
  have v : s.slots+1=2^(i+1)*w := by rw [f,g,Nat.pow_add,Nat.mul_assoc]
  obtain ⟨t,j⟩ := h.each (q+1)
  have u : (visit s (q+1)).phase=2^(i+1)*w+q := by
    rw [j,show s.phase=s.slots by simp [State.phase,e]]
    omega
  have c := small t.state u p b rfl
  have d1 : 2^(visit s (q+1)).gap≤2^i := Nat.pow_le_pow_right (by decide) c
  have d2 := t.state.rank.2
  have d3 := Nat.two_pow_pos (visit s (q+1)).gap
  let v0 := q+2^(visit s (q+1)).gap-1
  have e1 : (visit s (q+1)).slots=2^(i+1)*w+v0 := by unfold v0;omega
  have e2 : (turn (turn s)).slots=2^(i+1)*w+1 := by rw [h.two e];dsimp only;omega
  have p0 : v0<2^(i+1) := by rw [Nat.pow_succ];unfold v0;omega
  have p1 : 1<2^(i+1) := by rw [Nat.pow_succ];omega
  rw [e1,e2,Nat.testBit_two_pow_mul_add w p0,Nat.testBit_two_pow_mul_add w p1,
    if_neg (by omega),if_neg (by omega)]

theorem Valid.protected (h : Valid n s) (e : s.gap=0) (l : i<free s.slots)
    (p : 2≤j) (b : j≤2^i+1) (d : i<k) :
    (visit s j).slots.testBit k=(turn (turn s)).slots.testBit k := by
  rw [show j=j-1+1 by omega]
  exact protectedBit h e l (by omega) (by omega) d

theorem Valid.retained (h : Valid n s) (e : s.gap=0) (l : i<free s.slots)
    (b : j≤2^i+1) (d : free s.slots<k) :
    (visit s j).slots.testBit k=s.slots.testBit k := by
  by_cases p : j=0
  · rw [p];rfl
  by_cases p1 : j=1
  · rw [p1,visit,visit,h.active e,if_neg (by omega)]
  rw [h.protected e l (by omega) b (by omega),h.final e,if_neg (by omega)]

end Rule30.HeadRefund
