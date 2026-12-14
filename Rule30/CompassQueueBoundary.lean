import Rule30.CompassQueueEncoding

/-!
The distinction between the restarted observer and an always-on
moving test is necessary. For a fixed program all compiled inputs
are phases of one orbit in the moving frame. Even an arbitrary
predicate on the entire moving row, applied at every tick, cannot
recognize the halting inputs of the one-rule example below.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Queue
open Pulse (Word)
open CTS (Program initial next halted)
open Ruler (frame)

theorem nested (p : Program) (u v : Word) (h : body u≤body v) :
    frame ((code p).row u) ((panel p).P*(body v-body u))=(code p).row v := by
  rw [encoded,encoded,install,install,Panel.deck,Panel.deck,Chime.Panel.offset,
    formula,formula,Nat.pow_zero,Nat.one_mul,Nat.one_mul,show body u+1+(body v-body u)=body v+1 by omega]

def repeatOne : Program := ⟨1,by decide,fun _ => [true]⟩

theorem diverges : ¬Halts next halted (initial repeatOne [true]) := by
  rintro ⟨m,h⟩
  have e : iterateSource next (initial repeatOne [true]) m=initial repeatOne [true] := by
    clear h
    induction m with
    | zero => rfl
    | succ m ih => exact ih
  rw [e] at h
  contradiction

theorem finishes : Halts next halted (initial repeatOne [false,false]) := ⟨2,rfl⟩

theorem noMovingTest (A : Row → Prop) :
    ¬(∀ w, Halts next halted (initial repeatOne w) ↔
      ∃ t, A (frame ((code repeatOne).row w) t)) := by
  intro h
  obtain ⟨t,f⟩ := (h [false,false]).mp finishes
  have u := nested repeatOne [true] [false,false] (by decide)
  apply diverges
  apply (h [true]).mpr
  refine ⟨(panel repeatOne).P*(body [false,false]-body [true])+t,?_⟩
  rwa [Ruler.add,u]

end Rule30.Rotor.Front.Pair.Compass.Queue
