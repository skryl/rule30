import Rule30.MovingReelArchTrace

/-! An unclocked detector for any fixed route. Compare a stationary
cell with itself one period later. The gap behavior cancels even
during a long flight. Equivalently, use one finite spatial cone. -/
namespace Rule30.MovingReel
open CyclicScan

def changed (p : List Bool) (x : Row) := x (-948)≠run x (duration p) (-948)

def lit (f : Twin.Update) (p : List Bool) (s : Register) (k : Nat) :=
  ((progress f p s k).advance f).a

variable {f : Twin.Update} {p : List Bool} {x y : Row} {s : Register} {t : Nat}

theorem changed.locality (h : ∀i : Int,-948-↑(duration p)≤i →
    i≤ -948+↑(duration p) → x i=y i) : changed p x ↔ changed p y := by
  rw [changed,changed,h _ (by omega) (by omega),light_cone h]

theorem Yard.offset (g : Yard x f p s) (k u : Nat) (l : u<duration p) :
    changed p (run x (duration p*k+u)) ↔ u=1589 ∧ lit f p s k≠lit f p s (k+1) := by
  have a := (g.each k).trip.isolated (g.each (k+1)).trip l
  rw [←run_add,←run_add,Nat.mul_succ,
    show duration p*k+duration p+u=duration p*k+u+duration p by omega] at a
  rwa [changed,←run_add]

theorem Yard.changed (g : Yard x f p s) (t : Nat) :
    MovingReel.changed p (run x t) ↔
      ∃ k,t=duration p*k+1589 ∧ lit f p s k≠lit f p s (k+1) := by
  constructor
  · intro h
    rw [←Nat.div_add_mod t (duration p),g.offset _ _ (Nat.mod_lt _ (duration.pos p))] at h
    exact ⟨t/duration p,by rw [←h.1,Nat.div_add_mod],h.2⟩
  rintro ⟨k,rfl,e⟩
  exact (g.offset k 1589 (by unfold duration period;omega)).mpr ⟨rfl,e⟩

theorem Yard.defect (g : Yard x f p s) (k : Nat) :
    run x (duration p*k+1589) (-948)=(!lit f p s k) := by
  rw [run_add];exact (g.each k).trip.high

end Rule30.MovingReel
