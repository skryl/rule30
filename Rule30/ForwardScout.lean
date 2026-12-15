import Rule30.ForwardScoutRun

/-!
One temporary scout per pair replaces the count of left steps
and the run of zeros in ForwardLocal. Each scout travels west at
unit speed until failure or coincidence and can be relaunched
from the source at a later strobe. The persistent heads, origin
walker, coincidence and relaunch remain external operations.
-/
namespace Rule30.ForwardScout
open Rotor.Front.Pair.Compass
open Queue (code data launch)
open Queue.Echo (rows Test verdict atEnd atMark)
open CTS (Program next initial halted)
open Pulse (Word)
open ForwardBounce (coast start)
open ForwardTandem (loaded)
open ForwardLocal (Active System Live equipped serial table)

def alarm (size d : Nat) (x : Row) (test : Test) :=
  let a := start d x
  let L := rows d x
  ∃ t, Prime L d a t ∧ Reports L d a (serial size d x) test ⟨coast d a t,0⟩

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
  have r : Fits (rows d x) d on := by
    apply fits
    intro i
    unfold x
    rw [rows,Queue.encoded]
    exact (Queue.panel p).clock (launch 0 w) i
  rw [alarm,table,loaded]
  constructor
  · intro u
    exact ⟨t,(r.prime g).mpr m,(r.reports s h).mpr (ForwardLocal.complete s h u)⟩
  rintro ⟨j,q,u⟩
  obtain rfl := m.unique f ((r.prime g).mp q)
  exact ForwardLocal.sound s h ((r.reports s h).mp u)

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

end Rule30.ForwardScout
