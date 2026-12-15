import Rule30.ForwardDuetState

/-!
An exact report on any original Queue orbit using two forward
views. Each moves a pair by one site per tick of its own time.
In addition to the pair it tests one regular property of the
current right half-row at fixed strobes. The unbounded separation
of the views in time and the spatial extent of that property are
external resources. No unrestricted halt word is claimed.
-/
namespace Rule30.ForwardDuet
open Rotor.Front.Pair.Compass
open Queue (data code)
open Queue.Echo (Test verdict atEnd atMark)
open CTS (Program Config initial next halted)
open Pulse (Word)
open ForwardSlice (Device device)
open ForwardTandem (Film load)

inductive Reports (d : Nat) (table : Device) (test : Test) : State → Prop
  | read {x} : Seen d test x → Reports d table test x
  | follow {x y} : Move d table x y → Reports d table test y → Reports d table test x

def alarm (size d : Nat) (x : Row) (test : Test) :=
  let a := entry d x
  ∃ z, Prepare d a z ∧ Reports d (load size d x) test ⟨a,z,0⟩

variable {L : Film} {p : Program} {x : State} {v : Config p} {test : Test}

theorem sound (h : Active L x v) (g : Reports (data p).length (device p) test x) :
    Halts next (verdict test) v := by
  induction g generalizing v with
  | read a => exact ⟨0,h.seen.mp a⟩
  | follow a _ ih =>
    obtain ⟨n,f⟩ := ih (h.advance a)
    exact ⟨n+1,f⟩

theorem complete (h : Active L x v) (g : Halts next (verdict test) v) :
    Reports (data p).length (device p) test x := by
  obtain ⟨n,u⟩ := g
  induction n generalizing x v with
  | zero => exact .read (h.seen.mpr u)
  | succ n ih =>
    rw [iterateSource] at u
    by_cases e : halted v
    · rw [show next v=v by rw [next,e]] at u
      exact ih h u
    obtain ⟨y,f,k⟩ := h.next e
    exact .follow f (ih k u)

theorem correct (p : Program) (w : Word) (test : Test) :
    Halts next (verdict test) (initial p w) ↔
      alarm p.size (data p).length ((code p).row w) test := by
  obtain ⟨a,b,z,g,f,i,j⟩ := opened p w
  have h : Active (Queue.Echo.rows (data p).length ((code p).row w))
      ⟨entry (data p).length ((code p).row w),z,0⟩ (initial p w) :=
    ⟨a,b,⟨rfl,0,Fin.ext (by simp [initial,Queue.phase]),g⟩,f,j⟩
  rw [alarm,ForwardTandem.loaded]
  constructor
  · exact fun u => ⟨z,i,complete h u⟩
  rintro ⟨y,m,r⟩
  obtain rfl := i.unique m
  exact sound h r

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

end Rule30.ForwardDuet
