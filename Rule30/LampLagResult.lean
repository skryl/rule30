import Rule30.LampLagFresh

/-!
Repeated use of a newly written bit across two further writes of the
same register value. The first gate difference arrives 23 ticks after
the comparison, the first start difference at 25. On the actual orbit
the stationary alarm fires without any intervention or stored history.
-/
namespace Rule30.Quick.LampLag

set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

/-- One preparatory round, then a real short, short, long sequence.
The separate comparison puts back the earlier value of a single
cell. Both the site and the lookback are determined by the new row. -/
structure Written (v : Row) : Prop where
  sent : (gate true).fires (run v 7)
  changed : let u := run v 8
            run v (whenWritten u) (site u)≠u (site u)
  stale : let u := run v 8
          other u=restore (site u) (run v (whenWritten u)) u
  test : Delay (run v 8)

variable {x : Nat}

theorem write (h : Ready x) (p : Candidate (Quick.next x)) : Written (row x) := by
  exact ⟨(h.gates true 0 7 (by decide)).mpr ⟨rfl,p.1.2⟩,fresh h p,
    (restore_ne _ _ _ (fresh h p)).symm,by rw [h.pass];exact delay p.1 p.2⟩

theorem recurring (h : Ready x) (n : Nat) :
    ∃ j, n≤j ∧ j≤n+175 ∧ Written (run (row x) (8*j)) := by
  obtain ⟨i,l,r,a,m,b,d⟩ := LampLoop.triple h (n+1)
  obtain ⟨j,rfl⟩ : ∃ j, i=j+1 := ⟨i-1,by omega⟩
  refine ⟨j,by omega,by omega,?_⟩
  rw [h.round]
  apply write (h.stable j)
  refine ⟨a,?_⟩
  simp only [triple,Bool.and_eq_true,Bool.not_eq_true']
  exact ⟨⟨m,copies b⟩,(LampNand.zero_iff _).mp d⟩

/-- The starting tick may be an arbitrary ordinary tick. The alarm
fires 31 ticks after a qualifying preparatory round starts. -/
theorem window (h : Ready x) (t : Nat) :
    ∃ r, t≤r ∧ r<t+1408 ∧ Written (run (row x) r) ∧
      alarm.fires (run (row x) (r+31)) := by
  obtain ⟨j,l,q,p⟩ := recurring h ((t+7)/8)
  refine ⟨8*j,by omega,by omega,p,?_⟩
  rw [show 31=8+23 by decide,run_add,run_add]
  exact p.test.result.1

/-- Standard finite inputs and the simultaneous advancing right edge. -/
theorem growing (w : List Bool) (n : Nat) :
    ∃ j, n≤j ∧ j≤n+175 ∧
      let v := run (code.row (w++[true])) (8*j)
      Written v ∧ v (3+↑(w.length+8*j))=true ∧ ∀ i>w.length+8*j, v (3+↑i)=false := by
  obtain ⟨j,l,r,p⟩ := recurring (ready (w++[true])) n
  rw [←encoded] at p
  exact ⟨j,l,r,p,Quick.high w j⟩

/-- No six-tick lookback suffices in general. On this ready input
only site two can work and it has been high for the entire interval.
The example concerns the general ready domain, including a low pair. -/
theorem sharp :
    let v := row 1072
    Written v ∧ ∀ k : Int, 1≤k → k≤4 → ∀ t, 2≤t → t<8 →
      ¬Quiet (restore k (run v t) (run v 8)) := by
  have h : Ready 1072 := by decide
  have p : Candidate (Quick.next 1072) := by decide +kernel
  have sole : ∀ i : Fin 4, works (Quick.next 1072) i=true → i.val=1 := by decide +kernel
  have hold : ∀ i : Fin 9, 2≤i.val → (sweep 1072 i.val).testBit 1=true := by decide +kernel
  refine ⟨write h p,?_⟩
  intro k a b t l r q
  by_cases g : run (row 1072) t k=run (row 1072) 8 k
  · rw [restore_eq _ _ _ g,h.pass] at q
    exact q 23 (by decide) (delay p.1 p.2).result.1
  rw [restore_ne _ _ _ g,h.pass] at q
  let i : Fin 4 := ⟨(k-1).toNat,by omega⟩
  have e : k=1+↑i.val := by change k=1+↑(k-1).toNat;omega
  rw [e] at q
  have s := sole i ((works_iff p.1 i).mpr q)
  have f : k=2 := by omega
  apply g
  rw [f,h.partial t (by omega),h.partial 8 (by decide)]
  change (sweep 1072 t).testBit 1=(sweep 1072 8).testBit 1
  exact (hold ⟨t,by omega⟩ l).trans (hold ⟨8,by decide⟩ (by decide)).symm

end Rule30.Quick.LampLag
