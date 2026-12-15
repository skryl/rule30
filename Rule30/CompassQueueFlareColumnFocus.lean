import Rule30.CompassQueueFlareColumnTime
import Rule30.CompassQueueFlareFocusAny

/-! Any table and tape, at one selected opening among the initial
letters or just after them. A caller chooses the opening at setup.
The two-tick test has no access to this choice. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Column
open Pulse (Word)
open Plan (Target)

theorem prepared {x : Row} {t : Nat} {b : Bool}
    (h : Key.Open (run x t) (Focus.station t) b) : Armed x (site 0) := by
  have a : Base x (site 0) 47 := Key.exterior h
    (by unfold Focus.station Key.address gate;omega) (by unfold Focus.station;omega)
  obtain ⟨s,j,p,e⟩ := Key.displacement h
  have l : -11≤Key.correction j := by unfold Key.correction;repeat' first | split | omega
  rw [show Key.correction (Key.index b)=0 by cases b <;> rfl] at e
  have far : 13≤s := by unfold Focus.station Key.address gate at e;omega
  have v (i : Int) (hi : i<13) : x i=bit (47+(i-site 0)) := by
    rw [p.1 _ (by omega),same (i:=Key.phase j+(i-s)) (j:=Key.phase j+(i-143-s)) (by omega),
      ←p.1 (i-143) (by omega),a _ (by unfold site;omega)]
    exact same (by omega)
  refine ⟨a,?_⟩
  change Center.Reverse.word x 9 4 = 8
  rw [Center.Reverse.word,Center.Reverse.word,Center.Reverse.word,Center.Reverse.word,
    Center.Reverse.word,v _ (by decide),v _ (by decide),v _ (by decide),v _ (by decide)]
  decide

theorem chosen (d : Target) (f : Word → Nat) (w : Word) :
    Armed ((Focus.Any.code d f).row w) (site 0) := by
  rw [Focus.Any.installed]
  exact prepared (Focus.opens ..)

theorem response (d : Target) (f : Word → Nat) (w : Word) :
    detects ((Focus.Any.code d f).row w) ↔ f w ≤ w.length ∧
      d.marked (iterateSource CTS.next (CTS.initial d.prog w) (f w)) := by
  rw [equivalence (chosen d f w),← Prefix.hears,Focus.Any.response]

theorem safe (d : Target) (f : Word → Nat) (w : Word)
    (h : ¬Halts CTS.next d.marked (CTS.initial d.prog w)) :
    ¬detects ((Focus.Any.code d f).row w) :=
  fun p => h ⟨_,((response ..).mp p).2⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Column
