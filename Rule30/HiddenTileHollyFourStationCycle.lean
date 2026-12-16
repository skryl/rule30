import Rule30.HiddenTileHollyFourStationSlots

/-! Each N instruction performs the actual head test on the moving
ring, then returns to the same stationary sites. The three successive
nonzero words persist forever. A 1100 input instead becomes zero in
two turns, and the same happens after a one-cell interruption at 0100. -/
namespace Rule30.HiddenTile.Holly.Home.Four.Station

def repeatN : Program := fun _ => false
def testAt (n : Nat) : Program := fun k => decide (k=3*n)

variable {x z : Row} {n : Nat}

theorem cycle (n k : Nat) :
    state (maps repeatN) n 0 (3*k)=0 ∧
    state (maps repeatN) n 0 (3*k+1)=3 ∧
    state (maps repeatN) n 0 (3*k+2)=1 := by
  induction k with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ k ih =>
    rw [Nat.mul_succ]
    simp only [state,ih.1]
    exact ⟨rfl,rfl,rfl⟩

theorem never (n k : Nat) : state (maps repeatN) n 0 k≠4 := by
  obtain ⟨a,b,c⟩ := cycle n (k/3)
  rcases (show k=3*(k/3) ∨ k=3*(k/3)+1 ∨ k=3*(k/3)+2 by omega) with h|h|h
  · rw [←h] at a;rw [a];decide
  · rw [←h] at b;rw [b];decide
  rw [←h] at c;rw [c];decide

theorem survives (n k : Nat) : state (maps repeatN) n 3 k≠4 := by
  have s : state (maps repeatN) n 0 (k+1)=state (maps repeatN) n 3 k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [state,ih,state];rfl
  rw [←s];exact never _ _

theorem stopped (p : Program) (n k : Nat) : state (maps p) n 4 k=4 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [state,ih,maps]
    cases p (n+k) <;> rfl

theorem lastOne (p : Program) (n k : Nat) : state (maps p) n 2 (k+1)=4 := by
  induction k with
  | zero => rw [state,state,maps];cases p (n+0) <;> rfl
  | succ k ih => rw [state,ih,maps];cases p (n+(k+1)) <;> rfl

theorem atRest (p : Program) (n k : Nat) : state (maps p) n 2 k=4 ↔ 1≤k := by
  cases k with
  | zero => rw [state];decide
  | succ k => rw [lastOne];simp

theorem delayed (n k : Nat) : state (maps repeatN) n 5 k=4 ↔ 2≤k := by
  cases k with
  | zero => rw [state];decide
  | succ k =>
    have s : state (maps repeatN) n 5 (k+1)=state (maps repeatN) n 2 k := by
      induction k with
      | zero => rfl
      | succ k ih => rw [state,ih,state];rfl
    rw [s,atRest];omega

theorem Ready.circulates (g : Ready x repeatN n 0) (k : Nat) :
    queue repeatN n 0 (3*k)=4 ∧ queue repeatN n 0 (3*k+1)=9 ∧
    queue repeatN n 0 (3*k+2)=2 ∧ pin x (3*k)=false ∧
    admit x false (3*k)=true ∧ head x (3*k+4)=true := by
  obtain ⟨u,v,w⟩ := cycle n k
  have e : queue repeatN n 0 (3*k)=4 := by rw [queue,u];rfl
  have h := g.contact (3*k) (.inl e)
  have l := g.written (3*k)
  have r := g.readback (3*k)
  rw [e] at l
  rw [(g.slots _).1,e] at h
  rw [l] at r
  exact ⟨e,by rw [queue,v];rfl,by rw [queue,w];rfl,h,l,r⟩

theorem Ready.clock (g : Ready x repeatN 0 0) (t : Nat) :
    run x (t+period) sensor=run x t sensor ∧
    ¬found x t ∧ ¬detector.fires (run x t) := by
  have a := g.forever (k:=1) ⟨by decide,fun _ _ => rfl⟩ (never 0) t
  rw [Nat.mul_one] at a
  rw [g.vertical,g.spatial]
  exact ⟨a,fun ⟨k,_,h⟩ => never _ _ h,fun ⟨k,_,h⟩ => never _ _ h⟩

theorem Ready.alarm (g : Ready x repeatN n 5) (t : Nat) :
    (found x t ↔ ∃k,t=anchor k ∧ 2≤k) ∧
    (detector.fires (run x t) ↔ ∃k,t=anchor k ∧ 2≤k) := by
  simp only [g.vertical,g.spatial,delayed,true_and]

theorem Ready.broken (g : Ready x repeatN n 0) (k : Nat) :
    Ready (run (intervention x (3*k)) 5525) repeatN (n+3*k+1) 2 := by
  have h := g.alter (3*k)
  rw [(cycle n k).1] at h
  exact h

end Rule30.HiddenTile.Holly.Home.Four.Station
