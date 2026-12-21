import Rule30.TrackSpoolSpindlePortalShadeLatchRotorBitsDrive
import Rule30.TrackSpoolSpindlePortalShadeLatchRotorFeedReturn

/-!
The first three positive inputs set the initial register. Its final
predicate starts a fresh parity stream with zero count. After a
finite field of independent positive operands, a second eight-state
program reads the computed tally plus parity, saturated at three.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal.Shade.Latch.Rotor.Decision.Drive.Idle
open RingScan Carry Shadow.Control Counter Growth
open Quartet.Positive.Weight (tally parity)
set_option Elab.async false
set_option maxHeartbeats 4100000
set_option maxRecDepth 6200

def lead (s : Tape) :=
  Quartet.load (Quartet.selector false) (Quartet.Closure.bit true (Quartet.Closure.bit true s))
def program (u : Quartet.Positive.Bits) (k : Nat) (s : Tape) :=
  lead (Quartet.Closure.Weighted.body u 0 k s)
def machine (x y z : Bool) (g : List Control.Act) (a : Query) (u : Quartet.Positive.Bits)
    (k : Nat) (s : Tape) :=
  ready x y z g a (program u k s)

def date (g : List Control.Act) (k : Nat) := tick g+4769+3270*k
def site (g : List Control.Act) (k : Nat) := edge g+6372+4376*k

variable (x y z : Bool) (g : List Control.Act) (a : Query) (u : Quartet.Positive.Bits)
  (k : Nat) (s : Tape) (c : Bool)

theorem phaseAt : date g k%15=6 := by
  have e := epoch g
  unfold date
  omega

theorem arrive :
    let v := decision x y z g a
    let w := steps (machine x y z g a u k s) (date g k)
    Quartet.AtLabel w (site g k) (tally u v k) (Quartet.Positive.Weight.value (parity u v k)) ∧
    drop w (site g k)=s := by
  obtain ⟨h,d⟩ := enter x y z g a (program u k s)
  change drop _ _=Quartet.load (Quartet.selector false) (Quartet.Closure.Weighted.field u k s) at d
  obtain ⟨p,q⟩ := Quartet.selectAt false h d
  have e := Quartet.Closure.Weighted.run p q
  rw [Nat.zero_add,←steps_add,←steps_add,
    show tick g+(839+(3930+3270*k))=date g k by unfold date;omega,
    show edge g+1120+(5252+4376*k)=site g k by unfold site;omega] at e
  exact e

def read (u : Quartet.Positive.Bits) (v : Bool) (k : Nat) (c : Bool) :=
  Feed.Weighted.read (tally u v k) (parity u v k) c
def resume (x y z : Bool) (g : List Control.Act) (a : Query) (u : Quartet.Positive.Bits)
    (k : Nat) (c : Bool) (s : Tape) :=
  machine x y z g a u k (Feed.Weighted.redirect c s)

theorem returned :
    let v := decision x y z g a
    drop (steps (resume x y z g a u k c s) (date g k+770))
      (site g k+1064)=join (read u v k c) s := by
  obtain ⟨h,d⟩ := arrive x y z g a u k (Feed.Weighted.redirect c s)
  dsimp only
  rw [steps_add]
  exact Feed.Weighted.send h d

theorem act (h : List Control.Act) :
    let v := decision x y z g a
    let w := resume x y z g a u k c (Control.load h s)
    drop (steps w (date g k+770+Control.ticks h))
      (site g k+1064+Control.width h)=join (Control.run h (read u v k c)) s := by
  dsimp only
  rw [steps_add]
  exact Control.execute (by omega) (returned x y z g a u k _ c)

theorem tables (fs hs : List Control.Table) :
    let g := Control.script fs
    let v := a (Control.apply fs (Bits.binary x y z))
    let w := resume x y z g a u k c (Control.load (Control.script hs) s)
    drop (steps w (date g k+770+2976*hs.length))
      (site g k+1064+4392*hs.length)=join (Control.apply hs (read u v k c)) s := by
  have h := act x y z (Control.script fs) a u k s c (Control.script hs)
  simp only [decision,Control.semantics,(Control.geometry hs).1,(Control.geometry hs).2] at h
  exact h

/-- For either generated predicate, the four two-bit choices give
four different classes. The first bit toggles the incoming parity. -/
theorem pair (v : Bool) :
    (classify (tally u v 2+(parity u v 2).toNat)).val=
      (v ^^ u 0).toNat+2*(v ^^ u 0 ^^ u 1).toNat := by
  simp only [tally,parity]
  cases v <;> cases u 0 <;> cases u 1 <;> rfl

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal.Shade.Latch.Rotor.Decision.Drive.Idle
