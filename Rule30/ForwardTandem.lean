import Rule30.ForwardTandemState

/-!
An observation criterion for arbitrary Queue programs. Two one-way
cursors read the same original film. Neither can return to a past
row or reset an anchor. The finite control uses strict blank records
and two fixed transfer rates. The cursors can have unbounded lag,
and each blank test can span an unbounded spatial interval.
-/
namespace Rule30.ForwardTandem
open Rotor.Front.Pair.Compass
open Queue (code data)
open Queue.Echo (Test rows verdict atMark atEnd)
open Pulse (Word)
open CTS (Program Config initial next halted)
open ForwardSlice (Device device)

inductive Reports (L : Film) (d : Device) (test : Test) : Rig → Prop
  | read {x} : Seen L test x → Reports L d test x
  | follow {x y} : Command L d x y → Reports L d test y → Reports L d test x

def alarm (size d : Nat) (x : Row) (test : Test) :=
  let L := rows d x
  ∃ a c, Start L a c ∧ Reports L (load size d x) test ⟨a,c,0⟩

variable {L : Film} {p : Program} {x : Rig} {v : Config p} {test : Test}

theorem sound (h : Tracks L x v) (g : Reports L (device p) test x) :
    Halts next (verdict test) v := by
  induction g generalizing v with
  | read a => exact ⟨0,h.seen.mp a⟩
  | follow a _ ih =>
    obtain ⟨n,f⟩ := ih (h.advance a)
    exact ⟨n+1,f⟩

theorem complete (h : Tracks L x v) (g : Halts next (verdict test) v) :
    Reports L (device p) test x := by
  obtain ⟨n,u⟩ := g
  induction n generalizing x v with
  | zero => exact .read (h.seen.mpr u)
  | succ n ih =>
    rw [iterateSource] at u
    by_cases e : halted v
    · rw [show next v=v by rw [next,e]] at u
      exact ih h u
    obtain ⟨y,f⟩ := h.command e
    exact .follow f (ih (h.advance f) u)

theorem correct (p : Program) (w : Word) (test : Test) :
    Halts next (verdict test) (initial p w) ↔
      alarm p.size (data p).length ((code p).row w) test := by
  obtain ⟨a,c,f,g⟩ := begin p w
  have h : Tracks (rows (data p).length ((code p).row w)) ⟨a,c,0⟩ (initial p w) :=
    ⟨rfl,0,Fin.ext (by simp [initial,Queue.phase]),g⟩
  rw [alarm,loaded]
  constructor
  · exact fun z => ⟨a,c,f,complete h z⟩
  rintro ⟨a',c',f',g'⟩
  obtain ⟨rfl,rfl⟩ := f.unique f'
  exact sound h g'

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

end Rule30.ForwardTandem
