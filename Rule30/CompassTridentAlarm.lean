import Rule30.CompassTridentCommand

/-!
An installed Queue is read by two adjacent pairs and seven walkers.
All walkers have speed at most one and test only the fixed origin.
Arbitrary spatial separations and shared instantaneous finite control
are still external resources.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Trident

open Queue (data code)
open Queue.Echo (Test verdict atEnd atMark)
open Pulse (Word)
open CTS (Program next halted)
open ForwardBounce (Desk State)
open ForwardLocal (serial)
open ForwardSlice (Device)

def Seen (d : Nat) (test : Test) (x : State) (u : Bank) :=
  ∃ bit b z, Read d x.front u bit b z ∧ test x.slot bit

inductive Reports (d : Nat) (a : Desk) (v : Bank) (table : Device) (test : Test) :
    State → Bank → Prop
  | read {x u} : Seen d test x u → Reports d a v table test x u
  | follow {x u y z} : Command d a v table x u y z →
      Reports d a v table test y z → Reports d a v table test x u

def alarm (size d : Nat) (x : Row) (test : Test) :=
  let a := ForwardBounce.start d x
  let v := initial d
  ∃ t, Prime d a v t ∧
    Reports d a v (serial size d x) test ⟨ForwardBounce.coast d a t,0⟩ v

variable {d : Nat} {a : Desk} {s t : Trestle.Bank} {v w : Bank}
  {p : Device} {x : State} {test : Test}

theorem Sync.seen (h : Sync s v) : Seen d test x v ↔ Trestle.Seen d test x s := by
  constructor
  · rintro ⟨_,_,_,f,k⟩
    obtain ⟨_,u,_⟩ := h.read' f
    exact ⟨_,_,_,u,k⟩
  rintro ⟨_,_,_,f,k⟩
  obtain ⟨_,u,_⟩ := h.read f
  exact ⟨_,_,_,u,k⟩

theorem Sync.reports (h : Sync s v) (g : Sync t w) :
    Reports d a v p test x w ↔ Trestle.Reports d a s p test x t := by
  constructor
  · intro f
    induction f generalizing t with
    | read m => exact .read (g.seen.mp m)
    | follow m _ ih =>
      obtain ⟨_,u,l⟩ := h.command' g m
      exact .follow u (ih l)
  intro f
  induction f generalizing w with
  | read m => exact .read (g.seen.mpr m)
  | follow m _ ih =>
    obtain ⟨_,u,l⟩ := h.command g m
    exact .follow u (ih l)

theorem equiv (size d : Nat) (x : Row) (test : Test) :
    alarm size d x test ↔ Trestle.alarm size d x test := by
  have h := initial_sync d
  constructor
  · rintro ⟨t,p,q⟩
    exact ⟨t,h.prime.mp p,(h.reports h).mp q⟩
  rintro ⟨t,p,q⟩
  exact ⟨t,h.prime.mpr p,(h.reports h).mpr q⟩

theorem correct (p : Program) (w : Word) (test : Test) :
    Halts next (verdict test) (CTS.initial p w) ↔
      alarm p.size (data p).length ((code p).row w) test := by
  rw [equiv,Trestle.correct]

theorem ordinary (p : Program) (w : Word) :
    Halts next halted (CTS.initial p w) ↔
      alarm p.size (data p).length ((code p).row w) atEnd := by
  rw [←correct]
  simp [Halts,verdict,atEnd,halted]

theorem marked (p : Plan.Target) (w : Word) :
    Halts next p.marked (CTS.initial p.prog w) ↔
      alarm p.prog.size (data p.prog).length ((code p.prog).row w) (atMark p.mark.val) := by
  rw [←correct]
  simp [Halts,verdict,atMark,Plan.Target.marked,Fin.ext_iff]

end Rule30.Rotor.Front.Pair.Compass.Trident
