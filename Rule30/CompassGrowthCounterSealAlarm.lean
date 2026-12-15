import Rule30.CompassGrowthCounterSealSeed

/-!
The fixed detector reads 0011 at ordinary sites -2 through 1.
Only a low active ray can trip it. Both the completed bit and,
on a clear gate, a single input one tick before are causal.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Seal
open Stop (detector fires)
open Ruler (frame)

theorem event {n : Nat} {z : Row} (h : Queue.Flare.Socket z n) :
    detector.eventually z ↔ z (Queue.Flare.terminal n)=false := by
  rw [←h.exact]
  exact exists_congr fun _ => fires _

namespace Board
variable (b : Board)

def arrival := b.delay+Stop.alarm b.station

theorem signal (l : frame b.x b.delay (-↑b.depth)=false) :
    detector.fires (run b.seed b.arrival) ∧
      ∀ t<b.arrival, ¬detector.fires (run b.seed t) := by
  have a := b.armed.sent (b.received.trans l)
  rw [←b.restored.1] at a
  have f := Queue.Flare.first.shift a (fun t ht h =>
    b.safe (Nat.le_of_lt ht) ((fires _).mpr h))
  exact ⟨(fires _).mpr f.1,fun t ht h => f.2 t ht ((fires _).mp h)⟩

theorem quiet (l : frame b.x b.delay (-↑b.depth)=true) :
    ¬detector.eventually b.seed := by
  rintro ⟨t,h⟩
  by_cases u : t≤b.delay
  · exact b.safe u h
  rw [show t=b.delay+(t-b.delay) by omega,run_add,b.restored.1] at h
  exact b.armed.silent (b.received.trans l) ⟨_,(fires _).mp h⟩

theorem exact : detector.eventually b.seed ↔ frame b.x b.delay (-↑b.depth)=false := by
  cases l : frame b.x b.delay (-↑b.depth)
  · exact iff_of_true ⟨_,(b.signal l).1⟩ rfl
  exact iff_of_false (b.quiet l) (by decide)

theorem output (v : Bool) :
    detector.eventually (replace (run b.seed b.delay) b.target v) ↔ v=false := by
  rw [b.restored.1]
  have f : Queue.Flare.Socket (replace b.destination b.target v) b.station := by
    apply Stop.Wave.below b.armed
    intro i hi
    rw [replace,if_neg (by unfold target;omega)]
  rw [event f,replace,if_pos (show Queue.Flare.terminal b.station=b.target from rfl)]

theorem causal :
    (∃ t,detector.fires (Guard.edit b.seed b.delay b.target t)) ↔
      ¬detector.eventually b.seed := by
  let v := !(run b.seed b.delay b.target)
  have a : (v=false) ↔ ¬detector.eventually b.seed := by
    rw [b.exact,←b.received,←b.restored.1]
    simp [v]
  rw [←a,←b.output]
  constructor
  · rintro ⟨t,h⟩
    rw [Guard.edit] at h
    split at h
    · rename_i e;exact False.elim (b.safe (Nat.le_of_lt e) h)
    exact ⟨_,h⟩
  rintro ⟨t,h⟩
  exact ⟨b.delay+t,by rw [Guard.edit,if_neg (by omega),Nat.add_sub_cancel_left];exact h⟩

theorem contact {t : Nat} (e : t+1=b.delay) (l : run b.seed t (b.target-1)=false)
    (c : run b.seed t b.target=false) (v : Bool) :
    let z := replace (run b.seed t) (b.target+1) v
    run z 1 b.target=v ∧ (detector.eventually z ↔ v=false) := by
  let y := run b.seed t
  let z := replace y (b.target+1) v
  have h : b.target≥13 := by unfold target Queue.Flare.terminal Queue.Flare.gate;omega
  have g : ∀ i<b.target+1,z i=run b.seed t i := by
    intro i hi
    rw [show z=replace y (b.target+1) v from rfl,replace,if_neg (by omega)]
  have a : run z 1 b.target=v := by
    change localRule (z (b.target-1)) (z b.target) (z (b.target+1))=v
    rw [g _ (by omega),g _ (by omega),l,c]
    simp [z,replace,localRule]
  have r : Queue.Flare.Socket (run z 1) b.station := by
    apply Stop.Wave.below b.armed
    intro i hi
    change i<b.target at hi
    rw [←b.restored.1,←e,run,step,run,run,step,g _ (by omega),g _ (by omega),g _ (by omega)]
  have d : ¬detector.fires z := by
    intro p
    obtain ⟨p₀,p₁,p₂,p₃⟩ := (fires _).mp p
    apply b.safe (by omega : t≤b.delay)
    apply (fires _).mpr
    exact ⟨(g _ (by omega)).symm.trans p₀,(g _ (by omega)).symm.trans p₁,
      (g _ (by omega)).symm.trans p₂,(g _ (by omega)).symm.trans p₃⟩
  refine ⟨a,?_⟩
  change detector.eventually z ↔ v=false
  rw [←a]
  change detector.eventually z ↔ run z 1 (Queue.Flare.terminal b.station)=false
  rw [←event r]
  constructor
  · rintro ⟨_|s,j⟩
    · exact False.elim (d j)
    exact ⟨s,by rw [←run_add,Nat.add_comm];exact j⟩
  rintro ⟨s,j⟩
  exact ⟨1+s,by rw [run_add];exact j⟩

end Board
end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Seal
