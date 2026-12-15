import Rule30.ForwardEdgeTrail

/-!
Logical end tracking on the original Queue encoding. The active
write marker occupies the first variable rank of the next free
digit. Its two current literal readings select the next move.
External zero meters and an origin walker are still required.
This is not an autonomous pattern detector.
-/
namespace Rule30.ForwardEdge
open Rotor.Front.Pair.Compass
open Queue (data code launch)
open Queue.Echo (Test verdict atEnd atMark)
open Rotor.Front.Pair.Compass.Pulse (Word)
open CTS (Program Config initial next halted)
open ForwardSlice (Device device)
open ForwardTandem (loaded)
open ForwardBounce (Desk Seen)
open ForwardLocal (Fast serial table probe)

inductive Reports (d : Nat) (D : Device) (test : Test) : Control → Prop
  | read {x} : Seen (probe d) test x.desk → Reports d D test x
  | follow {x y} : Command d D x y → Reports d D test y → Reports d D test x

def alarm (size d : Nat) (x : Row) (test : Test) :=
  ∃ a, Setup d x a ∧ Reports d (serial size d x) test a

variable {p : Program} {O n : Nat} {x : Control} {c : Config p}
  {Ready : Desk → Prop} {test : Test}

theorem sound (f : Fast O (data p).length Ready) (h : Active O Ready n x c)
    (g : Reports (data p).length (device p) test x) : Halts next (verdict test) c := by
  induction g generalizing n c with
  | read u => exact ⟨0,(h.tracks.seen f.toFollows).mp u⟩
  | follow u _ ih =>
    obtain ⟨i,v⟩ := ih (h.advance f u)
    exact ⟨i+1,v⟩

theorem complete (f : Fast O (data p).length Ready) (h : Active O Ready n x c)
    (g : Halts next (verdict test) c) : Reports (data p).length (device p) test x := by
  obtain ⟨j,u⟩ := g
  induction j generalizing n x c with
  | zero => exact .read ((h.tracks.seen f.toFollows).mpr u)
  | succ j ih =>
    rw [iterateSource] at u
    by_cases e : halted c
    · rw [show next c=c by rw [next,e]] at u
      exact ih h u
    obtain ⟨y,m,k⟩ := h.step f e
    exact .follow m (ih k u)

theorem correct (p : Program) (w : Word) (test : Test) :
    Halts next (verdict test) (initial p w) ↔
      alarm p.size (data p).length ((code p).row w) test := by
  obtain ⟨a,e,h⟩ := setup p w
  have f : Fast (launch 0 w) (data p).length (on p w) := (ForwardLocal.equipped p w).1
  rw [alarm,table,loaded]
  constructor
  · exact fun u => ⟨a,e,complete f h u⟩
  rintro ⟨b,q,u⟩
  obtain rfl := e.unique f q
  exact sound f h u

theorem ordinary (p : Program) (w : Word) :
    Halts next halted (initial p w) ↔
      alarm p.size (data p).length ((code p).row w) atEnd := by
  rw [←correct]
  simp [Halts,verdict,atEnd,halted]

theorem marked (p : Plan.Target) (w : Word) :
    Halts next p.marked (initial p.prog w) ↔
      alarm p.prog.size (data p.prog).length ((code p.prog).row w) (atMark p.mark.val) := by
  rw [←correct]
  simp [Halts,verdict,atMark,Plan.Target.marked,Fin.ext_iff]

end Rule30.ForwardEdge
