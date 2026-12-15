import Rule30.TransitGaugeSide

/-!
The source transition subtracts one from both counts with
saturation at zero. Halting means exactly one count is zero.
No detector clock or first-contact qualification is supplied.
-/
namespace Rule30.Transit.Gauge

def siren : Detector := ⟨0,[true],by decide⟩
def tick (p : Nat × Nat) := (p.1-1,p.2-1)
def done (p : Nat × Nat) := ¬(p.1=0 ↔ p.2=0)

variable {x : Row} {m n : Nat}

theorem high : siren.fires x ↔ x 0=true := by
  constructor
  · exact fun h => h ⟨0,by decide⟩
  intro h j
  have e : j=⟨0,by decide⟩ := Fin.ext (by change j.val=0; have : j.val<1:=j.isLt;omega)
  rw [e]
  exact h

theorem Holds.trips (h : Holds x m n) :
    siren.fires (step x) ↔ done (m,n) := by
  rw [high,h.output]
  have xor : ∀ a b : Bool, (a ^^ b)=true ↔ ¬(a=true ↔ b=true) := by decide
  simp only [xor,decide_eq_true_eq,done]

def sim : Simulation tick done siren where
  Rel p y := Holds y p.1 p.2
  finish := by
    intro p y h z
    exact ⟨1,h.trips.mpr z⟩
  advance := by
    intro p y h z
    refine ⟨1,by decide,h.next (Classical.byContradiction z),?_⟩
    intro j hj
    rw [show j=0 by omega,run,high,h.left.center]
    decide

theorem Holds.first (h : Holds x m n) (u : m≠n) :
    siren.fires (run x (min m n+1)) ∧
    ∀ t<min m n+1, ¬siren.fires (run x t) := by
  have g := h.before (min m n) (Nat.min_le_left _ _) (Nat.min_le_right _ _)
  refine ⟨g.trips.mpr ?_,?_⟩
  · simp only [done]
    omega
  intro t ht
  rw [high,(h.before t (by omega) (by omega)).left.center]
  decide

theorem Holds.detects (h : Holds x m n) :
    siren.eventually x ↔ m≠n := by
  constructor
  · rintro ⟨t,e⟩ rfl
    rw [high,(h.equal t).left.center] at e
    contradiction
  exact fun u => ⟨_,(h.first u).1⟩

theorem exact (m n : Nat) (z : Row) : siren.eventually (seed m n z) ↔ m≠n :=
  (installed m n z).detects

theorem halts (m n : Nat) (z : Row) :
    Halts tick done (m,n) ↔ siren.eventually (seed m n z) :=
  sim.correct (installed m n z)

theorem unbounded (t : Nat) (z : Row) :
    (∀ i≤t, ¬siren.fires (run (seed t (t+1) z) i)) ∧
    siren.fires (run (seed t (t+1) z) (t+1)) ∧ ¬siren.eventually (seed t t z) := by
  have e := (installed t (t+1) z).first (by omega)
  rw [Nat.min_eq_left (by omega)] at e
  exact ⟨fun i hi => e.2 _ (by omega),e.1,fun g => (exact _ _ _).mp g rfl⟩

end Rule30.Transit.Gauge
