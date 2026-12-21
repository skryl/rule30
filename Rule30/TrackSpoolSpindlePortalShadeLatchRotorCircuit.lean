import Rule30.TrackSpoolSpindlePortalShadeLatchRotorBitsDrive
import Rule30.TrackSpoolSpindlePortalShadeLatchRotorFeedReturn
import Rule30.BobbinRelayRailTwinQuartetCircuit

/-!
The eight-state processor starts a two-input program with a Boolean
computed from its own output. The full score and a final label test
are added before the second register reads the saturated result.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal.Shade.Latch.Rotor.Decision.Drive.Idle.Two
open RingScan Carry Shadow.Control Counter Growth
open Grid.Revisit.ClockRail.Machine
open Quartet (Circuit AtLabel)
set_option Elab.async false
set_option maxHeartbeats 4100000
set_option maxRecDepth 4700

def lead (s : Tape) := Quartet.load (Quartet.selector false) s
def machine (x y z : Bool) (g : List Control.Act) (a : Query) (p : Circuit) (u v : Tape)
    (k : Nat) (s : Tape) := ready x y z g a (lead (p.body u v k s))

def date (g : List Control.Act) (p : Circuit) (k : Nat) := tick g+839+p.time*k
def site (g : List Control.Act) (p : Circuit) (k : Nat) := edge g+1120+p.width*k

def bridge (c : Bool) (s : Tape) := Quartet.Closure.bit false (Feed.Weighted.redirect c s)

theorem send {w s : Tape} {n i : Nat} {j : Quartet.Label} {c : Bool}
    (h : AtLabel w n i j) (d : drop w n=bridge c s) :
    drop (steps w 2735) (n+3690)=join (encode (classify (i+(Circuit.extra j).toNat)) c) s := by
  obtain ⟨m,z⟩ := Quartet.Positive.openSlot (b:=false) (s:=Feed.Weighted.redirect c s) h d
  obtain ⟨r,t⟩ := Quartet.Port.readPair m z
  obtain ⟨q,e⟩ := Restart.charge (by omega) r t
  rw [show (true != Quartet.Port.both (Quartet.Positive.act false j))=Circuit.extra j by
    cases j <;> rfl] at q
  have u := Rotor.launch (by omega) q e
  rw [←steps_add,←steps_add,←steps_add,show n+2626+92+713+259=n+3690 by omega] at u
  exact u

variable (x y z : Bool) (g : List Control.Act) (a : Query) (p : Circuit) (u v : Tape)
  (k : Nat) (s : Tape) (c : Bool)

theorem phaseAt : date g p k%15=6 := by
  have t := epoch g
  rw [date,Nat.add_mod,Nat.mul_mod,p.uniform.phase,Nat.zero_mul]
  omega

theorem beginAt :
    let w := steps (machine x y z g a p u v k s) (tick g+839)
    AtLabel w (edge g+1120) 0 (Quartet.input (decision x y z g a) false) ∧
    drop w (edge g+1120)=p.body u v k s := by
  obtain ⟨h,d⟩ := enter x y z g a (lead (p.body u v k s))
  have e := Quartet.selectAt false h d
  rw [←steps_add] at e
  exact e

theorem arrive :
    let b := decision x y z g a
    let w := steps (machine x y z g a p u v k s) (date g p k)
    AtLabel w (site g p k) (p.count u v b k) (p.state u v b k) ∧
    drop w (site g p k)=s := by
  obtain ⟨h,d⟩ := beginAt x y z g a p u v k s
  have e := Circuit.run h d
  rw [←steps_add] at e
  exact e

def read (p : Circuit) (u v : Tape) (b : Bool) (k : Nat) (c : Bool) :=
  encode (classify (p.total u v b k)) c

def resume (x y z : Bool) (g : List Control.Act) (a : Query) (p : Circuit) (u v : Tape)
    (k : Nat) (c : Bool) (s : Tape) := machine x y z g a p u v k (bridge c s)

theorem returned :
    let b := decision x y z g a
    drop (steps (resume x y z g a p u v k c s) (date g p k+2735))
      (site g p k+3690)=join (read p u v b k c) s := by
  obtain ⟨h,d⟩ := arrive x y z g a p u v k (bridge c s)
  dsimp only
  rw [steps_add]
  exact send h d

theorem act (h : List Control.Act) :
    let b := decision x y z g a
    let w := resume x y z g a p u v k c (Control.load h s)
    drop (steps w (date g p k+2735+Control.ticks h))
      (site g p k+3690+Control.width h)=join (Control.run h (read p u v b k c)) s := by
  dsimp only
  rw [steps_add]
  exact Control.execute (by omega) (returned x y z g a p u v k _ c)

theorem tables (fs hs : List Control.Table) :
    let g := Control.script fs
    let b := a (Control.apply fs (Bits.binary x y z))
    let w := resume x y z g a p u v k c (Control.load (Control.script hs) s)
    drop (steps w (date g p k+2735+2976*hs.length))
      (site g p k+3690+4392*hs.length)=join (Control.apply hs (read p u v b k c)) s := by
  have h := act x y z (Control.script fs) a p u v k s c (Control.script hs)
  simp only [decision,Control.semantics,(Control.geometry hs).1,(Control.geometry hs).2] at h
  exact h

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal.Shade.Latch.Rotor.Decision.Drive.Idle.Two
