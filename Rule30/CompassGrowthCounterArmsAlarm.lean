import Rule30.CompassGrowthCounterArmsWire

/-!
Both arms use one stationary receiver. At any early round boundary,
a single change to the wire admits either continuation. The other
cells, register values, program, detector and absolute deadline agree.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Arms
open Stop (detector)

namespace Loaded
variable {k : Nat} {p : Program k} {m : Money} {t : Nat} {v : Bool} {z : Row}
  (w : Loaded p m t v z)
include w

theorem equivalent :
    Halts (Two.step (machine p)) (Two.stopped (machine p)) (candidate p m t v) ↔
      detector.eventually z := by
  have d : 8*(suffix p m t).length≤focus k m := by rw [suffix,length,focus];omega
  have r := (w.observed (Nat.le_of_lt w.toStart.through) (Nat.le_refl _)).2
  rw [w.toStart.complete,←r,w.ready.event d,←w.ready.flow.2,suffix,length,wire,
    show site (count k m) (count k m)=Queue.Flare.terminal (focus k m) by
      unfold site Queue.Flare.terminal Queue.Flare.gate focus;omega]

theorem alarm (h : Halts (Two.step (machine p)) (Two.stopped (machine p)) (candidate p m t v)) :
    let d := 209*count k m+26-t
    detector.fires (run z d) ∧ ∀ i<d, ¬detector.fires (run z i) := by
  have f : 8*(suffix p m t).length≤focus k m := by rw [suffix,length,focus];omega
  have a := w.ready.first f ((w.ready.event f).mp (w.equivalent.mp h))
  rw [arrival,suffix,length,Stop.alarm,focus,
    show count k m-t+26*(8*count k m+1)=209*count k m+26-t by
      have := w.toStart.through
      omega] at a
  exact a

end Loaded

variable {k : Nat} (p : Program k) (m : Money) (b : Bool)

def row := record (stream p m) (count k m) b

def state (i : Nat) := path p m 0 b i

def edited (t : Nat) (v : Bool) :=
  Growth.replace (run (row p m b) t) (site (count k m) t) v

theorem launch (h : Valid p) : Loaded p m 0 b (row p m b) :=
  ⟨⟨h,rfl,Nat.zero_le _⟩,continuation (stream p m) (count k m) b (Nat.zero_le _),
    zero (stream p m) (count k m) b⟩

theorem edit {t : Nat} (h : Start p m t) (v : Bool) :
    Loaded p m t v (edited p m b t v) := by
  have f := Nat.le_of_lt h.through
  have a := (continuation (stream p m) (count k m) b f).replace v
  rw [position _ _ f] at a
  exact ⟨h,a,by simp [edited,Growth.replace]⟩

theorem switch {t : Nat} (h : Start p m t) (v : Bool) (g : (state p m b t).pc≠none) :
    let j := site (count k m) t
    let y := edited p m b t v
    let s := {state p m b t with pc := some (slot k t,v)}
    (∀ a,a≠j → y a=run (row p m b) t a) ∧
      machine p s.pc=instruction p (slot k t) v ∧
      (Halts (Two.step (machine p)) (Two.stopped (machine p)) s ↔ detector.eventually y) := by
  have f := ((launch p m b h.valid).live (Nat.zero_le _) (Nat.le_of_lt h.through) g).1
  refine ⟨fun _ e => if_neg e,rfl,?_⟩
  dsimp only
  rw [state,f,candidate,h.valid.same m h.entry _ v]
  exact (edit p m b h v).equivalent

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Arms
