import Rule30.WatchHeadCanalRun

/-! A locked Canal station is a permanent obstruction to building
a fresh link through it. The incompatibility is already visible on
the first eight cells of the possible extension, with phase fixed.
The eastern continuation may change arbitrarily on every tick. -/
namespace Rule30.MovingLink

open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal

/-- At a station of phase t the next station lies 41 cells east
and is one tick behind. This is a test of the first k extension cells. -/
def Fits (x : Row) (d : Int) (t k : Nat) :=
  ∀ i : Fin k, x (d+1+↑i.val)=ground (t+12) (40-i.val)

variable {x : Row} {d : Int} {t : Nat}

set_option maxHeartbeats 4000000 in
private theorem separated : ∀ p : Fin 13, ∀ z ∈ safe p.val,
    ¬∀ i : Fin 8, z.testBit i.val=ground (p.val+12) (40-i.val) := by
  decide +kernel

theorem eight (h : Locked x d t) : ¬Fits x d t 8 := by
  obtain ⟨_,z,a,b⟩ := h
  intro e
  apply separated ⟨t%13,by omega⟩ z a
  intro i
  have u := (b i.val (by omega)).trans (e i)
  simpa only [ground,field,show (t%13+12)%13=(t+12)%13 by omega] using u

theorem seven (d : Int) :
    Locked (lay d 8 184) d 8 ∧ Fits (lay d 8 184) d 8 7 := by
  constructor
  · exact ⟨lower _ _ _,184,by decide,fun i _ => (upper _ _ _ _).symm⟩
  have h : ∀ i : Fin 7, (184:Nat).testBit i.val=ground (8+12) (40-i.val) := by
    decide +kernel
  intro i
  rw [upper,h i]

def Driven (y : Nat → Row) (d : Int) :=
  ∀ n i, i ≤ d+11 → y (n+1) i=step (y n) i

variable {y : Nat → Row}

theorem driven (x : Row) (d : Int) : Driven (run x) d := fun _ _ _ => rfl

theorem preserved (h : Locked (y 0) d t) (f : Driven y d) (n : Nat) :
    Locked (y n) d (t+n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    obtain ⟨l,z,u,v⟩ := ih.step.2
    rw [←Nat.add_assoc]
    refine ⟨?_,z,u,?_⟩
    · intro i
      rw [f _ _ (by omega),l]
    intro i hi
    rw [f _ _ (by omega)]
    exact v i hi

theorem barrier (h : Locked (y 0) d t) (f : Driven y d) (n : Nat) :
    ¬Fits (y n) d (t+n) 8 := eight (preserved h f n)

end Rule30.MovingLink
