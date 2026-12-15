import Rule30.HiddenTileHollyToggleClock

/-! A constant linear feedback rule. All seven nonzero words are
visited before the input returns. A single missed admission at any
return kills the oscillator. -/
namespace Rule30.HiddenTile.Holly.Home.Toggle

def feedback : Program := fun _ i => Hub.first i ^^ Hub.second i
def ring (q : Fin 7) : Value := [0,5,6,1,7,3,2][q.val]!
def phase (k : Nat) : Fin 7 := ⟨k%7,Nat.mod_lt _ (by decide)⟩

theorem seven (k : Nat) : state (maps feedback) 0 0 k=ring (phase k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h : phase (k+1)=phase (k%7+1) := by apply Fin.ext;unfold phase;dsimp;omega
    rw [state,ih,h]
    exact (by decide : ∀q : Fin 7,next (feedback 0) (ring q)=ring (phase (q.val+1))) (phase k)

theorem distinctSlots (q a : Fin 7) :
    ring q≠4 ∧ (ring q=ring a ↔ q=a) := by decide +revert +kernel

theorem idle (n k : Nat) : state (maps feedback) n 4 k=4 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [state,ih];rfl

variable {x : Row}

theorem computed (g : Ready x feedback 0 0) (k : Nat) :
    pin x k=(head x k ^^ waiting x k) ∧ head x (k+3)=pin x k := by
  refine ⟨?_,(g.three k).1⟩
  rw [g.arrival,(g.digits k).1,(g.digits k).2.1]
  rfl

theorem oscillator (g : Ready x feedback 0 0) (t : Nat) :
    run x (t+69537) sensor=run x t sensor ∧ ¬found x t ∧ ¬detector.fires (run x t) := by
  have r : Repeats feedback 0 1 := ⟨by decide,fun _ _ => rfl⟩
  have a (k : Nat) : state (maps feedback) 0 0 k≠4 := by
    rw [seven];exact (distinctSlots _ 0).1
  refine ⟨g.forever r a t,?_⟩
  simp [g.vertical,g.spatial,a]

theorem lost (g : Ready x feedback 0 0) (k t : Nat) :
    let z := run (change x (7*k) false) 2550
    pin x (7*k)=true ∧ run z (mark t) sensor=false ∧ (found z t ↔ ∃j,t=anchor j) ∧
      (detector.fires (run z t) ↔ ∃j,t=anchor j) := by
  have h : state (maps feedback) 0 0 (7*k)=0 := by
    rw [seven,show phase (7*k)=0 by apply Fin.ext;unfold phase;dsimp;omega]
    rfl
  have a := g.write (7*k) false
  rw [h] at a
  change Ready _ _ _ 4 at a
  simp only [a.pulse,a.vertical,a.spatial,idle,g.arrival,h,and_true,iff_self,and_self]
  exact ⟨rfl,rfl⟩

theorem fixed : ∃e : Encoding,∀w,Ready (e.row w) feedback 0 (Queue.input w) :=
  periodic (p:=feedback) (n:=0) (s:=1) ⟨by decide,fun _ _ => rfl⟩

end Rule30.HiddenTile.Holly.Home.Toggle
