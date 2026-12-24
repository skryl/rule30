import Rule30.BobbinLogicTailPrimeEpochSwitchScanRelay

/-! A common recurrence time for consecutive sweeps on an arbitrarily
chosen finite prefix. All assertions use one uninterrupted run. -/

namespace Rule30.WriteChain.Scan

set_option maxHeartbeats 5000000

def device (v : Word) (n : Nat) (outer : Row) := ordinary (strip v n outer) 0

theorem laps (u : Word) (c : Bool) (n k : Nat) :
    Agree n (evolve (inlet c) u (4^n*k)) u := by
  induction k with
  | zero =>
    rw [Nat.mul_zero]
    exact fun _ _ => rfl
  | succ k ih =>
    rw [Nat.mul_succ]
    exact fun i hi => (cycle c u n _ i hi).trans (ih _ hi)

structure Running (w : Wave) (c : Bool) (n t : Nat) (v : Word) : Prop where
  cells : Agree n (word w c 1 t) v
  states : ∀ i, i≤n → front w c (1+2*i) (t+i) = flow (c,false) v i

theorem running (u v : Word) (c : Bool) (n t : Nat) (outer : Row)
    (h : Agree n (evolve (inlet c) u t) v) :
    Running (device u n outer) c n t v := by
  have a : Agree n (word (device u n outer) c 1 t) v :=
    fun i hi => ((forever u n outer c t).1 i hi).trans (h _ hi)
  have b : front (device u n outer) c 1 t=(c,false) := by
    have e := congrFun (fixed u n outer c) t
    rw [ports,Nat.zero_add] at e
    exact e
  refine ⟨a,fun i hi => ?_⟩
  rw [←diagonal (w:=device u n outer) (follows _ _) _ (by decide),b]
  exact a.flow_eq _ _ hi

theorem sessions (v : Word) (c : Bool) (n k : Nat) (outer : Row) :
    let w := device v n outer
    let t := 4^n*k
    Running w c n t v ∧ Running w c n (t+1) (sweep (c,false) v) := by
  have h := laps v c n k
  exact ⟨running _ _ _ _ _ _ h,running _ _ _ _ _ _ (h.sweep_eq (c,false))⟩

/-- Only the first n logical cells enter the finite initial patch. -/
theorem localized {u v : Word} {n : Nat} (h : Agree n u v) (outer : Row) :
    strip u n outer=strip v n outer := by
  have e := same_width.mpr h
  funext c z
  unfold strip
  split
  · rfl
  split
  · rfl
  split
  · rfl
  dsimp only
  rw [e _ (by omega)]

end Rule30.WriteChain.Scan
