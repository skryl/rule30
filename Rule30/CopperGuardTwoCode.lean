import Rule30.CopperGuardTwoAlarm

/-!
An explicit finite patch for every word, including the empty word.
Its footprint, the mask and the aperture to the original execution
depend on the length. The actual contents can depend on all input bits.
-/
namespace Rule30.Rotor.Front.Pair.Compass.CopperGuard.Two
open Pulse (Word)
open Queue.Tower.Sentry.Canal
open Repetition

def floor : Int := -328
def roof (m : Nat) := Queue.stop prog-site (slot m) (date m)
def width (m : Nat) := (roof m-floor).toNat
def encoding : Encoding where
  left := Queue.Tower.Sentry.Canal.wall
  right := ⟨[false],by decide⟩
  start _ := floor+1
  data w := List.ofFn fun i : Fin (width w.length) => start w (floor+1+↑i.val)

theorem left (w : Word) : Lower (start w) floor 0 := by
  have h : Lower (start w) 0 5 := (signal ..).1
  exact (Coupler.downstream h 8).phase (by decide)

theorem right (w : Word) (i : Int) (h : roof w.length<i) : start w i=false :=
  (signal ..).2.1 i h

theorem installed (w : Word) : encoding.row w=start w := by
  funext i
  rw [Encoding.row]
  dsimp only [encoding]
  by_cases h : i≤floor
  · rw [if_pos (by omega),wall_read]
    have z := left w (floor+1-i-1).toNat
    rw [show floor-↑(floor+1-i-1).toNat=i by omega] at z
    exact z.symm
  rw [if_neg (by omega)]
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn,
      show floor+1+↑(i-(floor+1)).toNat=i by omega]
  rename_i a
  simp only [List.length_ofFn,width] at a
  rw [right w i (by omega)]
  simp [Period.read]

theorem decision (w : Word) :
    let x := encoding.row w
    (Watched.alarm.eventually x ↔ Halts CTS.next CTS.halted (source w)) ∧
    (Failed (run x) 0 ↔ Watched.alarm.eventually x) ∧
    (true∉w → Watched.Control.First x (due (date w.length))) := by
  rw [installed]
  have a : Watched.alarm.eventually (start w) ↔ true∉w := by
    refine ⟨fun h u => quiet w u h,fun g => ⟨_,(alert w g).1⟩⟩
  refine ⟨a.trans (draining w).symm,?_,alert w⟩
  have f := (signal (slot w.length) (date w.length) (data (payload w))).2.2.2
  rw [capture,vote,decide_eq_false_iff_not] at f
  exact f.trans a.symm

end Rule30.Rotor.Front.Pair.Compass.CopperGuard.Two
