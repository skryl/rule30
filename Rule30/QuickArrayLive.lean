import Rule30.QuickPriority

/-!
The selected location performs the NAND recurrence indefinitely.
Every 17 rounds at least one report transports a bit into the
next operand. Every nine rounds have at least one missing report.
-/
namespace Rule30.Quick.Priority

def Copy (x : Row) (k t : Nat) :=
  let j : Int := site k
  let b := run x t (j+4)
  run x (t+4) (j+2)=b ∧ (lamp k).fires (run x (t+6)) ∧
    run x (t+8) (j+1)=b ∧ run x (t+8) (j+2)=b

variable {f : Nat → Bool} {k : Nat}

theorem First.feedback (h : First f k) (n : Nat) :
    let j : Int := site k
    let y := run (wire f) (21+8*n)
    let v := run (wire f) (21+8*(n+1))
    v (j+1)=nand (y (j+1)) (!y (j+3) && !y (j+4) && y (j+5)) ∧ v (j+2)=v (j+1) := by
  obtain ⟨z,r,e⟩ := h.model (8*(n+1))
  dsimp only
  simp only [e _ (show 8*n≤8*(n+1) by omega) 1 (by decide),
    e _ (show 8*n≤8*(n+1) by omega) 3 (by decide),
    e _ (show 8*n≤8*(n+1) by omega) 4 (by decide),
    e _ (show 8*n≤8*(n+1) by omega) 5 (by decide),
    e _ (Nat.le_refl _) 1 (by decide),e _ (Nat.le_refl _) 2 (by decide)]
  exact r.cascade n

theorem First.live (h : First f k) (n : Nat) :
    (∃ i, n≤i ∧ i<n+17 ∧ Copy (wire f) k (21+8*i)) ∧
    (∃ i, n≤i ∧ i<n+9 ∧ ¬(lamp k).fires (run (wire f) (21+(8*i+6)))) := by
  obtain ⟨z,r,e⟩ := h.model (8*(n+17))
  constructor
  · obtain ⟨i,l,u,a,b,c,d,_⟩ := r.recurring n
    rw [←run_add] at a b c d
    refine ⟨i,l,u,?_⟩
    unfold Copy
    dsimp only
    rw [Nat.add_assoc,Nat.add_assoc,Nat.add_assoc,
      h.compare r (e _ (by omega) _ (by decide)),e _ (by omega) _ (by decide),
      e _ (by omega) _ (by decide),e _ (by omega) _ (by decide),e _ (by omega) _ (by decide)]
    exact ⟨a,b,c,d⟩
  obtain ⟨i,l,u,a⟩ := (r.ongoing n).2
  exact ⟨i,l,u,fun b => a ((h.compare r (e _ (by omega) _ (by decide))).mp b)⟩

theorem First.reuse (h : First f k) (n : Nat) :
    ∃ i, n≤i ∧ i<n+17 ∧ Copy (wire f) k (21+8*i) ∧
      let t := 21+8*i
      let j : Int := site k
      let y := run (wire f) (t+8)
      run (wire f) (t+16) (j+1)=
        nand (run (wire f) t (j+4)) (!y (j+3) && !y (j+4) && y (j+5)) := by
  obtain ⟨i,l,u,p⟩ := (h.live n).1
  refine ⟨i,l,u,p,?_⟩
  dsimp only
  have e := (h.feedback (i+1)).1
  rw [show 21+8*(i+1+1)=21+8*i+16 by omega,show 21+8*(i+1)=21+8*i+8 by omega,
    p.2.2.1] at e
  exact e

theorem repeats (l : List Bool) (k : Nat) :
    (∀ t, ∃ d≥t, (lamp k).fires (run (code.row l) d)) ↔ First (flags l) k := by
  rw [encoded]
  constructor
  · intro h
    obtain ⟨d,_,u⟩ := h 0
    exact (selects _ _).mp ⟨d,u⟩
  intro h t
  obtain ⟨i,a,_,p⟩ := (h.live t).1
  exact ⟨21+8*i+6,by omega,p.2.1⟩

end Rule30.Quick.Priority
