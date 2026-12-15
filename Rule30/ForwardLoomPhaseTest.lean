import Rule30.ForwardLoomPhaseUnique

/-! A finite test against the calibrated reference. The test
never inspects the moving tap or a lower site. -/
namespace Rule30.SparseTag.Tuned.Visit
open Rotor.Front.Pair.Compass.Queue.Flare.Focus.Path (seed)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open Watched.Control.Motion.Vault.Ray (walk)
open ForwardLoom.Duel (Layout)
open History (atSample span cut depth base seedTop)

variable (v : Visit)

def duration := v.epoch%((seed program).P*2^(Duel.address v.size+2))
def reference := walk (base v.size) v.duration

theorem predicted (i : Nat) (l : i<span v.size) :
    v.reference.testBit (span v.size-i)=v.ray (Layout.ridge program-↑i) := by
  have g := depth v.size
  have a : cut v.size≤Layout.ridge program-↑i := by
    unfold span Layout.ridge at *
    omega
  rw [ray,Clock.reduce _ _ _ _ a,reference,←(seedTop v.size).run v.duration (span v.size-i)]
  rw [show cut v.size+↑(span v.size-i)=Layout.ridge program-↑i by
    unfold span Layout.ridge at *
    omega]
  rfl

def passes (r : Int) (x : Bits) (v : Visit) :=
  v.edge==r && decide (span v.size≤x.length) &&
    (let z := v.reference
     (List.range (span v.size)).all fun i => x[i]?==some (z.testBit (span v.size-i)))

variable {r : Int} {x : Bits} {v w : Visit} {y : Row}

theorem accepts : passes r x v=true ↔ v.edge=r ∧ span v.size≤x.length ∧
    ∀ i<span v.size,x[i]?=some (v.ray (Layout.ridge program-↑i)) := by
  simp only [passes,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.all_eq_true,
    List.mem_range,and_assoc]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    forall_congr' fun i => forall_congr' fun a => by rw [v.predicted i a]

theorem Track.shrunk (a : v.Track y) (h : passes v.edge (History.sample y v.edge q) w=true) : w=v := by
  obtain ⟨e,l,d⟩ := accepts.mp h
  rw [History.sample,List.length_ofFn] at l
  apply Overlap.unique
  refine ⟨e,?_⟩
  intro i hi hj
  by_cases z : Layout.ridge program<i
  · rw [w.above _ z,v.above _ z]
  have k : (Layout.ridge program-i).toNat<span w.size := by unfold span;omega
  have y := d _ k
  rw [atSample _ _ (by omega),show Layout.ridge program-↑(Layout.ridge program-i).toNat=i by omega,
    show v.edge-↑(Layout.ridge program-i).toNat=v.edge-(Layout.ridge program-i) by omega,
    a.physical i hj] at y
  exact (Option.some.inj y).symm

theorem Track.matching (a : v.Track y) (w : Visit) (q : Nat) :
    passes v.edge (History.sample y v.edge q) w=true ↔ w=v ∧ span v.size≤q := by
  constructor
  · intro h
    have b := a.shrunk h
    subst w
    have l := (accepts.mp h).2.1
    rw [History.sample,List.length_ofFn] at l
    exact ⟨rfl,l⟩
  rintro ⟨rfl,l⟩
  refine accepts.mpr ⟨rfl,by rw [History.sample,List.length_ofFn];exact l,?_⟩
  intro i hi
  have g := depth w.size
  have d : cut w.size<Layout.ridge program-↑i := by
    unfold span Layout.ridge at *
    omega
  rw [atSample _ _ (by omega),←a.physical _ d]
  rw [show w.edge-(Layout.ridge program-(Layout.ridge program-↑i))=w.edge-↑i by omega]

end Rule30.SparseTag.Tuned.Visit
