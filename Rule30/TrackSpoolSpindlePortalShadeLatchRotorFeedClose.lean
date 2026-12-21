import Rule30.TrackSpoolSpindlePortalShadeLatchRotorFeedRun
import Rule30.TrackSpoolSpindlePortalShadeLatchRotorFeedOpen
import Rule30.BobbinRelayRailTwinQuartetClosureRun

/-!
Splice an arbitrary new program after any finite number of weighted
instructions. The entire initial prefix is unchanged. The new suffix
is prepared using only the dimensions of the preceding computation.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal.Shade.Latch.Rotor.Decision.Drive.Feed.Weighted
open RingScan Carry Shadow.Control Counter Growth
open Quartet.Positive.Weight (tally parity)
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000

def body (u : Quartet.Positive.Bits) (k : Nat) (s : Tape) :=
  Quartet.Closure.loader false (Quartet.Closure.Weighted.field u k s)

def patch (z : List Bool) (b : Bool) (g : List Control.Act) (a : Query)
    (u : Quartet.Positive.Bits) (k : Nat) (s : Tape) :=
  Rec.concat (seed z b g a u) (site z.length g k)
    (Quartet.Closure.prepare (date z.length g k) s)

variable (z : List Bool) (b : Bool) (g : List Control.Act) (a : Query) (u : Quartet.Positive.Bits)
  (k : Nat) (s : Tape)

theorem shape :
    Quartet.Closure.Form (body u k) (1201+(5252+4376*k)) (887+(3930+3270*k)) :=
  (Quartet.Closure.Form.loader false).append (Quartet.Closure.Weighted.layout u k)

theorem original :
    body u k (Quartet.Positive.Weight.tail u k 0)=
    Quartet.Stream.deck (programs false (Quartet.Positive.Weight.program u)) 0 0 := by
  rw [body,Quartet.Closure.Weighted.continuation,programs,Quartet.Stream.put_slot,
    Quartet.Stream.preload]
  rfl

theorem openPatch :
    patch z b g a u k s=
    Buffer.openTape (tape z b g a) (ray z.length g) (time z.length g) (body u k s) := by
  have p : (time z.length g+495*blocks z.length g)%15=4 := by
    have h := (phase z.length g).1
    omega
  have d := (shape u k).replace (time z.length g+495*blocks z.length g)
    s (Quartet.Positive.Weight.tail u k 0)
  rw [original,Quartet.Closure.stock,p] at d
  rw [Buffer.openTape,←show blocks z.length g=Buffer.size (time z.length g) from rfl,
    d,Quartet.Closure.assoc]
  rw [←show start z.length g=Buffer.cut (ray z.length g) (time z.length g) from rfl,
    show start z.length g+(1201+(5252+4376*k))=site z.length g k by
      unfold site position Quartet.Positive.Weight.ray;omega,
    show time z.length g+495*blocks z.length g+(887+(3930+3270*k))=date z.length g k by
      unfold date tick Quartet.Positive.Weight.tickAt;omega]
  rfl

theorem field (j r : Nat) (l : j<k) (h : r<4376) :
    patch z b g a u k s (site z.length g j+r)=
      if r=222 ∨ r=225 then u j else Quartet.Positive.Slot.template Quartet.Positive.Weight.gates r := by
  rw [patch,Rec.concat,if_pos (by unfold site Quartet.Positive.Weight.ray;omega)]
  exact projection z b g a u j r h

theorem launch :
    let v := answer z b g a
    let y := steps (patch z b g a u k s) (date z.length g k)
    Quartet.AtLabel y (site z.length g k) (count z.length g v+tally u v k)
      (Quartet.Positive.Weight.value (parity u v k)) ∧
    drop y (site z.length g k)=s := by
  have e := Buffer.connectAny (release z b g a) (body u k s)
  rw [←openPatch,body,Quartet.Closure.loader,Nat.zero_add] at e
  obtain ⟨r,d⟩ := Quartet.Port.start e.2.1 e.2.2
  obtain ⟨q,l⟩ := Quartet.selectAt false r d
  have h := Quartet.Closure.Weighted.run q l
  rw [←steps_add,←steps_add,←steps_add,
    ←show blocks z.length g=Buffer.size (time z.length g) from rfl,
    ←show start z.length g=Buffer.cut (ray z.length g) (time z.length g) from rfl,
    show time z.length g+495*blocks z.length g+(48+(839+(3930+3270*k)))=date z.length g k by
      unfold date tick Quartet.Positive.Weight.tickAt;omega,
    show start z.length g+81+1120+(5252+4376*k)=site z.length g k by
      unfold site position Quartet.Positive.Weight.ray;omega] at h
  exact h

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal.Shade.Latch.Rotor.Decision.Drive.Feed.Weighted
