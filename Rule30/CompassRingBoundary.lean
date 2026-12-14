import Rule30.CompassRingRun

/-!
Without the launch condition the same moving ray lights on every
input in a short interval. For the pilot, even arbitrary predicates
on a whole current moving row cannot replace the restarted observer.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Ring
open CTS (initial next)
open HeadPilot (q live)
open Ruler (frame)
open Pulse (Word)

theorem raw (w : Word) : ∃ t, t≤12 ∧ run (code.row w) (32*t) (119+↑(32*t:Nat))=true := by
  let s := launch 0 w
  refine ⟨12-s%13,by omega,?_⟩
  rw [encoded]
  change q.after (live s) (12-s%13) 119=true
  rw [advance,residueCell _ _ (by decide),show (s+(12-s%13))%13=12 by omega]
  decide

theorem embedded (w : Word) :
    ∃ t, q.after (code.row []) t=code.row w := by
  have h : launch 0 []≤launch 0 w := by
    have := shape w
    rw [launch,launch,body]
    exact Nat.mul_le_mul_left _ (by omega)
  refine ⟨launch 0 w-launch 0 [],?_⟩
  rw [encoded,encoded,row,advance,Nat.add_sub_of_le h,row]

theorem hit : Halts next Plan.pilot.marked (initial Plan.pilot.prog [false,false,true]) :=
  ⟨2,⟨rfl,rfl⟩⟩

theorem miss : ¬Halts next Plan.pilot.marked (initial Plan.pilot.prog []) := by
  rintro ⟨m,a⟩
  exact Queue.silent (p:=Plan.pilot) (c:=initial Plan.pilot.prog []) rfl m a

theorem noMovingTest (A : Row → Prop) :
    ¬(∀ w, Halts next Plan.pilot.marked (initial Plan.pilot.prog w) ↔
      ∃ t, A (frame (code.row w) t)) := by
  intro h
  obtain ⟨t,f⟩ := (h _).mp hit
  obtain ⟨a,z⟩ := embedded [false,false,true]
  apply miss
  apply (h []).mpr
  refine ⟨q.P*a+t,?_⟩
  rw [Ruler.add]
  change A (frame (q.after (code.row []) a) t)
  rwa [z]

end Rule30.Rotor.Front.Pair.Compass.Ring
