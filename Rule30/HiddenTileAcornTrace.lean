import Rule30.HiddenTileAcornState

/-! The register and sample are physical bits. A failed coincidence
rearms the register for the next test, as does every report. -/
namespace Rule30.HiddenTile.Acorn

def Armed (x : Row) := State x 0 (x 1)

def reg (x : Row) (n : Nat) := run x (22*n) 1
def datum (x : Row) (n : Nat) := run x (22*n+20) 3

variable {x : Row} {p n t : Nat} {e : Bool}

theorem State.wait (h : State x 0 e) (l : p≤20) : State (run x p) p e := by
  induction p with
  | zero => exact h
  | succ p ih =>
    have c := (ih (by omega)).next (by omega)
    rw [Nat.mod_eq_of_lt (by omega : p+1<22),if_neg (by omega)] at c
    exact c

theorem State.sample (h : State x 0 e) :
    State (run x 21) 21 (update e (run x 20 3)) := by
  have c := (h.wait (p:=20) (by decide)).next (by decide)
  rw [if_pos rfl] at c
  exact c

theorem State.rearm (h : State x 0 e) :
    State (run x 22) 0 (update e (run x 20 3)) := by
  have c := h.sample.next (by decide)
  rw [if_neg (by decide : 21≠20)] at c
  exact c

theorem Armed.ready (a : Armed x) (n : Nat) : State (run x (22*n)) 0 (reg x n) := by
  induction n with
  | zero => exact a
  | succ n ih =>
    have r := ih.rearm
    rw [reg,Nat.mul_succ,run_add,r.pin]
    exact r

theorem Armed.write (a : Armed x) (n : Nat) :
    reg x (n+1)=update (reg x n) (datum x n) := by
  rw [reg,Nat.mul_succ,datum,run_add,run_add]
  exact (a.ready n).rearm.pin

theorem Armed.tick (a : Armed x) (n p : Nat) (l : p<22) :
    detector.fires (run x (22*n+p)) ↔ p=20 ∧ reg x n=false ∧ datum x n=false := by
  rw [run_add]
  by_cases v : p=21
  · rw [v,(a.ready n).sample.hit (by decide)]
    simp
  rw [((a.ready n).wait (by omega)).hit l]
  by_cases c : p=20
  · rw [c,datum,run_add]
  simp [c]

theorem Armed.continuous (a : Armed x) (t : Nat) :
    detector.fires (run x t) ↔
      t%22=20 ∧ reg x (t/22)=false ∧ datum x (t/22)=false := by
  have c := a.tick (t/22) (t%22) (by omega)
  rwa [show 22*(t/22)+t%22=t by omega] at c

theorem Armed.report (a : Armed x) (j : Nat) :
    detector.fires (run x (22*j+20)) ↔ reg x j=false ∧ datum x j=false := by
  rw [a.tick j 20 (by decide),and_iff_right rfl]

theorem Armed.pair (a : Armed x) (u : datum x n=false) (v : datum x (n+1)=false) :
    detector.fires (run x (22*n+20)) ∨ detector.fires (run x (22*(n+1)+20)) := by
  rw [a.report,a.report,a.write,u,v,update]
  cases reg x n <;> simp

theorem Armed.previous (a : Armed x) (b : x 1=true)
    (h : detector.fires (run x t)) :
    ∃ n, t=22*(n+1)+20 ∧ datum x n=false ∧ datum x (n+1)=false := by
  obtain ⟨l,r,d⟩ := (a.continuous t).mp h
  cases z : t/22 with
  | zero =>
    rw [z,reg,show 22*0=0 by decide,run,b] at r
    contradiction
  | succ n =>
    rw [z,a.write,update] at r
    rw [z] at d
    exact ⟨n,by omega,(Bool.or_eq_false_iff.mp r).2,d⟩

theorem Armed.detects (a : Armed x) (b : x 1=true) :
    detector.eventually x ↔ ∃ n, datum x n=false ∧ datum x (n+1)=false := by
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨n,_,u,v⟩ := a.previous b h
    exact ⟨n,u,v⟩
  rintro ⟨n,u,v⟩
  rcases a.pair u v with c|c
  · exact ⟨_,c⟩
  exact ⟨_,c⟩

theorem Armed.first (a : Armed x) (b : x 1=true)
    (u : datum x n=false) (v : datum x (n+1)=false)
    (h : ∀ i<n, ¬(datum x i=false ∧ datum x (i+1)=false)) :
    detector.fires (run x (22*(n+1)+20)) ∧
    ∀ t<22*(n+1)+20, ¬detector.fires (run x t) := by
  have quiet : ∀ t<22*(n+1)+20, ¬detector.fires (run x t) := by
    intro s l hit
    obtain ⟨i,g,q⟩ := a.previous b hit
    exact h i (by omega) q
  exact ⟨(a.pair u v).resolve_left (quiet _ (by omega)),quiet⟩

end Rule30.HiddenTile.Acorn
