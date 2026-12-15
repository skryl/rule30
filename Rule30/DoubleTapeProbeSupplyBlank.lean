import Rule30.DoubleTapeProbeSupplySwitch

/-! A fully local test for an empty interval. One constant
ray for q ticks forces all 2q rays immediately above it to
have started blank. This works for either constant value. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Supply
open Ruler
set_option Elab.async false

def Blank (x : Row) (j : Int) (q : Nat) :=
  ∀ i, j<i → i≤j+2*q → x i=false

def Quiet (x : Row) (j : Int) (q : Nat) :=
  ∀ s<q, gate (frame x s) j=false

variable {x y : Row} {j : Int} {q : Nat}

theorem Blank.step (e : Blank x j (q+1)) : Blank (frame x 1) j q := by
  intro i l u
  rw [Rotor.tick,e _ l (by omega),e (i+1) (by omega) (by omega),
    e (i+2) (by omega) (by omega)]
  rfl

theorem Blank.gate (e : Blank x j (q+1)) : Supply.gate x j=false := by
  rw [Supply.gate,e _ (by omega) (by omega),e _ (by omega) (by omega)]
  rfl

theorem restore (low : gate x j=false) (tail : Blank (frame x 1) j q) :
    Blank x j (q+1) := by
  induction q with
  | zero =>
    have z := Bool.or_eq_false_iff.mp low
    intro i l u
    rcases show i=j+1 ∨ i=j+2 by omega with e|e
    · rw [e,z.1]
    rw [e,z.2]
  | succ q ih =>
    have p := ih (fun i l u => tail i l (by omega))
    let k := j+2*(↑q+1)
    have y := tail k (by unfold k;omega) (by unfold k;omega)
    rw [Rotor.tick,p k (by unfold k;omega) (by unfold k;omega),Bool.false_xor] at y
    have m := Bool.or_eq_false_iff.mp y
    intro i l u
    rcases show i≤j+2*(↑q+1) ∨ i=k+1 ∨ i=k+2 by unfold k;omega with e|e|e
    · exact p i l (by omega)
    · rw [e,m.1]
    rw [e,m.2]

theorem blank : Blank x j q ↔ Quiet x j q := by
  induction q generalizing x with
  | zero => exact ⟨fun _ s u => by omega,fun _ i l u => by omega⟩
  | succ q ih =>
    constructor
    · intro e s l
      cases s
      · rw [Ruler.origin,e.gate]
      next s =>
        rw [Nat.add_comm,Ruler.add]
        exact (ih.mp e.step) _ (by omega)
    intro f
    apply restore
    · simpa only [Ruler.origin] using f 0 (by omega)
    apply ih.mpr
    intro s l
    rw [←Ruler.add]
    exact f _ (by omega)

theorem Quiet.hold (e : Quiet x j q) (s : Nat) (le : s≤q) :
    frame x s j=x j := by
  induction s with
  | zero => rw [Ruler.origin]
  | succ s ih =>
    rw [update,e _ (by omega),Bool.xor_false,ih (by omega)]

theorem quiet : Quiet x j q ↔ ∀ s≤q, frame x s j=x j := by
  refine ⟨Quiet.hold,fun e s l => ?_⟩
  have u := update x s j
  rw [e _ (by omega),e _ (by omega)] at u
  exact (show ∀ a b : Bool, a=(a ^^ b) → b=false by decide) _ _ u

structure Disrupt (x y : Row) (j : Int) (q : Nat) : Prop where
  hold : Quiet x j q
  fire : ∃ s<q, gate (frame y s) j=true

theorem Blank.disrupt (e : Blank x j q) {i : Int}
    (l : j<i) (u : i≤j+2*q) (d : y i≠x i) :
    Disrupt x y j q := by
  refine ⟨blank.mp e,?_⟩
  apply Classical.byContradiction
  intro m
  have g : Quiet y j q := by
    intro s lo
    cases a : Supply.gate (frame y s) j
    · rfl
    exact False.elim (m ⟨s,lo,a⟩)
  exact d (((blank.mpr g) i l u).trans (e i l u).symm)

theorem Disrupt.write (e : Disrupt x y j q) :
    ∃ s<q, frame x s j=x j ∧ frame x (s+1) j=x j ∧
      frame y (s+1) j= !frame y s j ∧
      (frame y s j≠frame x s j ∨ frame y (s+1) j≠frame x (s+1) j) := by
  obtain ⟨s,l,g⟩ := e.fire
  refine ⟨s,l,e.hold.hold _ (by omega),e.hold.hold _ (by omega),?_⟩
  rw [update,g,Bool.xor_true,e.hold.hold s (by omega),e.hold.hold (s+1) (by omega)]
  exact (show ∀ a b : Bool, (!a)=(!a) ∧ (a≠b ∨ (!a)≠b) by decide) _ _

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Supply
