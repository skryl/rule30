import Rule30.ForwardLocalState
import Rule30.ForwardLocalHeader

/-!
Both moving pairs observe only their own two adjacent sites on
the current ordinary tick. Neither accesses a half-row. A count
of left moves and a saturating zero-run clock remain per pair.
The auxiliary walker has just an origin test. These resources
are external, so this is a local sensing protocol and does not
provide an unrestricted local halting pattern.
-/
namespace Rule30.ForwardLocal
open Rotor.Front.Pair.Compass
open Queue (code data launch)
open Queue.Echo (Test verdict atEnd atMark)
open CTS (Program Config next initial halted)
open Pulse (Word)
open ForwardBounce (Desk State Seen Tracks coast start)
open ForwardTandem (loaded)
open ForwardSlice (Device device)

inductive Reports (d : Nat) (a : Desk) (table : Device) (test : Test) : State → Prop
  | read {x} : Seen (probe d) test x → Reports d a table test x
  | follow {x y} : Command d a table x y →
      Reports d a table test y → Reports d a table test x

def alarm (size d : Nat) (x : Row) (test : Test) :=
  let a := start d x
  ∃ t, Prime d a t ∧ Reports d a (serial size d x) test ⟨coast d a t,0⟩

variable {d : Nat} {p : Program} {w : Word} {a : Desk} {x : State} {c : Config p}
  {test : Test} {Ready : Desk → Prop}

theorem sound (s : System d w a Ready) (h : Active w Ready x c)
    (g : Reports d a (device p) test x) : Halts next (verdict test) c := by
  induction g generalizing c with
  | read u => exact ⟨0,(Tracks.seen h s.fast.toFollows).mp u⟩
  | follow u _ ih =>
    obtain ⟨n,v⟩ := ih (s.advance h u)
    exact ⟨n+1,v⟩

theorem complete (s : System d w a Ready) (h : Active w Ready x c)
    (g : Halts next (verdict test) c) : Reports d a (device p) test x := by
  obtain ⟨n,u⟩ := g
  induction n generalizing x c with
  | zero => exact .read ((Tracks.seen h s.fast.toFollows).mpr u)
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
  let x := (code p).row w
  let a := start d x
  let on := Live p (Queue.Echo.rows d x) (launch 0 w)
  obtain ⟨f,g⟩ := equipped p w
  have s : System d w a on := ⟨f,g,rfl,rfl⟩
  obtain ⟨t,m,z⟩ := s.prime
  have v := ForwardBounce.point_depth false 0 w
  have k := ForwardBounce.point_depth true 0 w
  change launch 0 w+t=ForwardBounce.point true 0 w at z
  rw [←s.first] at v
  rw [←z] at k
  have l := s.fast.move g v (Nat.le_of_lt m.forward) k (Nat.le_refl _)
  have h : Active w on ⟨coast d a t,0⟩ (initial p w) :=
    ⟨rfl,l,0,Fin.ext (by simp [initial,Queue.phase]),Nat.le_refl _,z⟩
  rw [alarm,table,loaded]
  constructor
  · exact fun u => ⟨t,m,complete s h u⟩
  rintro ⟨r,q,u⟩
  obtain rfl := m.unique f q
  exact sound s h u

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

end Rule30.ForwardLocal
