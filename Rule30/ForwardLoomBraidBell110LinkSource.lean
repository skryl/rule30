import Rule30.ForwardLoomBraidBell110LinkClock

namespace Rule30.ForwardLoom.Braid.Bell110Dock.East.Link
open Rule30.HiddenTile
open Pulse110 (Phase stored)
open Bell110 (Ready lap)
open Rule30.Packet (Has agree)
open Routing.Op (LeftEq readied)
open Holly.Home (low pulse label rail)
open Rotor.Front.Pair.Compass (stock)

open Rotor.Front.Pair.Compass
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Refrain (program current aligned ready)
open Watched.Control.Motion.Vault (Ray.walk)
variable (a : Bool)

theorem actual : (sender a).x=seed a := rfl

theorem locate (r j : Nat)
    (h : Ray.walk (Refrain.bits a >>> j) (2*2^r)=(Refrain.bits a >>> j) ^^^ 1) :
    (sender a).tap r=(13:Int)+↑j := by
  have u : Fast.Top (sender a).x ((13:Int)) (Refrain.bits a) := top a
  exact (sender a).locate (u.higher j) r h

theorem readAt (j t : Nat) :
    (sender a).row t ((13:Int)+↑j)=(Ray.walk (Refrain.bits a) (2*t)).testBit j :=
  (top a).run (2*t) j

theorem input :
    (sender a).tap 1=(13:Int)+↑(32:Nat) ∧ seed a ((sender a).tap 1)=a := by
  rw [locate a 1 32 (by cases a <;> decide +kernel),top]
  exact ⟨rfl,by cases a <;> decide +kernel⟩

theorem transition (k : Nat) :
    let c := sender true
    let i := Binary.elapsed program [true] k
    let j := Binary.elapsed program [true] (k+1)
    let s := current true k
    Binary.State c s i ∧ Binary.parse c 4 (c.row i) k s.tape=true ∧
    i<j ∧ (∀d,Binary.Move c [4] (c.row i) d ↔ i+d=j) ∧
    Binary.State c (current true (k+1)) j := by
  obtain ⟨p,q,t,u,m,h,v⟩ := Binary.move (loadedClock true) rfl (Refrain.active (k+1))
  dsimp only
  unfold current
  rw [Flare.Focus.Path.successor,←h]
  refine ⟨p,q,by omega,?_,v⟩
  intro d
  exact (m d).trans (Nat.add_left_cancel_iff.symm)

theorem train (k : Nat) :
    let c := sender true
    let i := Binary.elapsed program [true] (1+4*k)
    Binary.parse c 4 (c.row i) (1+4*k) (List.replicate (k+1) Siren.flag).flatten=true := by
  have h := (transition (1+4*k)).2.1
  rw [(Refrain.aligned k).1,Refrain.ready,Siren.rawTrain]
    at h
  exact h

theorem controlDone :
    let c := sender false
    Binary.parse c 4 (c.row 3) 1 []=true ∧ (current false 1).tape=[] := by
  have l : Flare.Focus.Path.live program [false] 1 := by
    intro i u
    have : i=0 := by omega
    subst i
    exact List.cons_ne_nil _ _
  obtain ⟨_,e,f⟩ := Binary.reaches (c:=sender false) rfl l
  exact ⟨(Binary.parsed _ e f 1 []).mpr ⟨rfl,rfl⟩,rfl⟩


theorem marked (a : Bool) :
    (∃t,alarm (seed a) t) ↔ Refrain.marked a := by
  rw [Refrain.mark]
  constructor
  · rintro ⟨t,h⟩
    exact ((physical a t).1.mp h).2
  exact fun g => ⟨21479,(physical a _).1.mpr ⟨rfl,g⟩⟩

end Rule30.ForwardLoom.Braid.Bell110Dock.East.Link
