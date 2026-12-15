import Rule30.ForwardSoloState

/-!
One main pair reads and times writes. A temporary scout may
leave the moving source and stop on failure or contact. One
origin walker cancels the observation delays. The receiver reads
only the given Rule 30 trajectory, with relaunch, coincidence
and finite control external to that trajectory.
-/
namespace Rule30.ForwardSolo
open Rotor.Front.Pair.Compass
open Queue (code data launch)
open Queue.Echo (rows Test verdict atEnd atMark)
open CTS (Program Config next initial halted)
open Pulse (Word)
open ForwardBounce (Desk Search)
open ForwardTandem (Film loaded)
open ForwardSlice (Device device)
open ForwardLocal (Live serial table)
open ForwardScout (probe)

inductive Reports (L : Film) (d : Nat) (H : Search) (table : Device) (test : Test) : State → Prop
  | read {x} : Seen H test x → Reports L d H table test x
  | follow {x y} : Command L d H table x y →
      Reports L d H table test y → Reports L d H table test x

def alarm (size d : Nat) (x : Row) (test : Test) :=
  let L := rows d x
  Reports L d (probe L d) (serial size d x) test ⟨source L 1 false,0⟩

variable {L : Film} {O d : Nat} {H : Search} {R : Desk → Prop} {p : Program}
  {x : State} {c : Config p} {test : Test}

theorem sound (s : System L O d H R) (h : Active O R x c)
    (g : Reports L d H (device p) test x) : Halts next (verdict test) c := by
  induction g generalizing c with
  | read u => exact ⟨0,(h.seen s.follows).mp u⟩
  | follow u _ ih =>
    obtain ⟨n,v⟩ := ih (s.advance h u)
    exact ⟨n+1,v⟩

theorem complete (s : System L O d H R) (h : Active O R x c)
    (g : Halts next (verdict test) c) : Reports L d H (device p) test x := by
  obtain ⟨n,u⟩ := g
  induction n generalizing x c with
  | zero => exact .read ((h.seen s.follows).mpr u)
  | succ n ih =>
    rw [iterateSource] at u
    by_cases e : halted c
    · rw [show next c=c by rw [next,e]] at u
      exact ih h u
    obtain ⟨y,m,k⟩ := s.step h e
    exact .follow m (ih k u)

theorem correct (p : Program) (w : Word) (test : Test) :
    Halts next (verdict test) (initial p w) ↔
      alarm p.size (data p).length ((code p).row w) test := by
  let d := (data p).length
  let L := rows d ((code p).row w)
  let O := launch 0 w
  have s : System L O d (probe L d) (Live p L O) := installed p w
  have h : Active O (Live p L O) ⟨source L 1 false,0⟩ (initial p w) :=
    ⟨rfl,⟨s.restart 1 (by omega),by simp [source,reset]⟩,0,
      Fin.ext (by simp [initial,Queue.phase]),rfl⟩
  rw [alarm,table,loaded]
  exact ⟨complete s h,sound s h⟩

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

end Rule30.ForwardSolo
