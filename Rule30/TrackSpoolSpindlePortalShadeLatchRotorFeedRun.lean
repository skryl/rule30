import Rule30.TrackSpoolSpindlePortalShadeLatchRotorFeedProjection
import Rule30.BobbinRelayRailTwinQuartetPinWeighted
import Rule30.BobbinRelayRailTwinQuartetSample

/-!
One unmodified orbit from an eight-state computation to a program
with positive input sites. Each operand controls a new parity.
The new parity also controls an arithmetic operation. A periodic
Quartet.Positive.Weight.tail can alternate both the label and the increment forever.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal.Shade.Latch.Rotor.Decision.Drive.Feed
open RingScan Carry Shadow.Control Counter Growth
open Quartet (AtLabel)
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 4500

variable (z : List Bool) (b : Bool) (g : List Control.Act) (a : Query) (c : Bool) (u : Quartet.Positive.Bits)

theorem every (k : Nat) :
    let v := answer z b g a
    let x := machine z b g a c u
    AtLabel (steps x (tickAt z.length g k)) (rayAt z.length g k)
      (count z.length g v) (Quartet.Positive.eval u (Quartet.input v c) k) ∧
    drop (steps x (tickAt z.length g k)) (rayAt z.length g k)=Quartet.Positive.stock u k 0 := by
  obtain ⟨p,d⟩ := resume z b g a c (Quartet.Positive.cards u 0)
  have h := Quartet.Positive.every (f:=u) p d k
  rw [←steps_add] at h
  exact h

theorem tables (fs : List Control.Table) (k : Nat) :
    let v := a (Control.point z b fs)
    let gs := Control.script fs
    let x := machine z b gs a c u
    AtLabel (steps x (tickAt z.length gs k)) (rayAt z.length gs k)
      (count z.length gs v) (Quartet.Positive.eval u (Quartet.input v c) k) ∧
    drop (steps x (tickAt z.length gs k)) (rayAt z.length gs k)=Quartet.Positive.stock u k 0 := by
  have h := every z b (Control.script fs) a c u k
  simp only [answer,Control.semantics] at h
  exact h

namespace Weighted
open Quartet.Positive.Weight (parity tally)

def seed (z : List Bool) (b : Bool) (g : List Control.Act) (a : Query) (u : Quartet.Positive.Bits) :=
  row z b g a false (Quartet.Positive.Weight.program u)
def date (m : Nat) (g : List Control.Act) (k : Nat) :=
  Quartet.Positive.Weight.tickAt (tick m g) k
def site (m : Nat) (g : List Control.Act) (k : Nat) :=
  Quartet.Positive.Weight.ray (position m g) k

theorem actual (k : Nat) :
    let v := answer z b g a
    let y := steps (seed z b g a u) (date z.length g k)
    AtLabel y (site z.length g k) (count z.length g v+tally u v k) (Quartet.Positive.Weight.value (parity u v k)) ∧
    drop y (site z.length g k)=Quartet.Positive.Weight.tail u k 0 := by
  obtain ⟨p,d⟩ := resume z b g a false (Quartet.Positive.Weight.program u)
  exact Quartet.Positive.Weight.run p d k

theorem projection (k j : Nat) (l : j<4376) :
    seed z b g a u (site z.length g k+j)=if j=222 ∨ j=225 then u k else
    Quartet.Positive.Slot.template Quartet.Positive.Weight.gates j :=
  Quartet.Positive.Weight.projection
    (layout z b g a false (Quartet.Positive.Weight.program u)).2 k j l

theorem periodic (k p : Nat) (e : ∀j,k≤j → u (j+p)=u j) :
    ∀j,site z.length g k≤j → seed z b g a u (j+4376*p)=seed z b g a u j :=
  Quartet.Positive.Weight.periodic
    (layout z b g a false (Quartet.Positive.Weight.program u)).2 k p e

theorem alternating (k : Nat) :
    let v := answer z b g a
    let y := steps (seed z b g a Quartet.Positive.Weight.high) (date z.length g (2*k))
    AtLabel y (site z.length g (2*k)) (count z.length g v+k) (Quartet.Positive.Weight.value v) ∧
    drop y (site z.length g (2*k))=Quartet.Positive.Weight.tail Quartet.Positive.Weight.high 0 0 := by
  have h := actual z b g a Quartet.Positive.Weight.high (2*k)
  have e := Quartet.Positive.Weight.alternating (answer z b g a) k
  dsimp only at h
  rw [e.1,e.2] at h
  exact h

theorem reading (k : Nat) :
    let v := answer z b g a
    let i := count z.length g v+tally u v k
    let t := date z.length g k+(15*i+18)
    let n := site z.length g k-1
    Rule30.run (RingScan.row (seed z b g a u)) t (↑t-↑n)=parity u v k := by
  have h := (actual z b g a u k).1
  rw [show site z.length g k=site z.length g k-1+1 by
    unfold site Quartet.Positive.Weight.ray;omega] at h
  have e := Quartet.Sample.parity h
  rw [←steps_add,←run_eq,atTime,Cascade.frame,Int.zero_add] at e
  exact e

theorem pulses (k r : Nat)
    (l : r≤count z.length g (answer z b g a)+tally u (answer z b g a) k) :
    let v := answer z b g a
    let i := count z.length g v+tally u v k
    let t := date z.length g k+(15*r+10)
    let n := site z.length g k-2
    Rule30.run (RingScan.row (seed z b g a u)) t (↑t-↑n)=(r != i) := by
  have h := (actual z b g a u k).1
  rw [show site z.length g k=site z.length g k-2+2 by
    unfold site Quartet.Positive.Weight.ray;omega] at h
  have e := Quartet.Sample.count h l
  rw [←steps_add,←run_eq,atTime,Cascade.frame,Int.zero_add] at e
  exact e

end Weighted
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal.Shade.Latch.Rotor.Decision.Drive.Feed
