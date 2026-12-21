import Rule30.TrackSpoolSpindlePortalShadeLatchRotorFeedClose
import Rule30.BobbinRelayRailTwinQuartetRead

/-!
A live handoff from the positive parity and tally processor back
into the eight-state register. Add the final parity to the tally.
The second register reads this sum, saturated at three, and a
program flag. Every operation takes place on the same orbit.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal.Shade.Latch.Rotor.Decision.Drive.Feed.Weighted
open RingScan Carry Shadow.Control Counter Growth
open Grid.Revisit.ClockRail.Machine
open Quartet.Positive.Weight (tally parity)
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option maxRecDepth 6500

def redirect (c : Bool) (s : Tape) :=
  Quartet.Port.pair.slot (Restart.room true (install c s))

def read (i : Nat) (p c : Bool) := encode (classify (i+p.toNat)) c

theorem send {x s : Tape} {n i : Nat} {p c : Bool}
    (h : Quartet.AtLabel x n i (Quartet.Positive.Weight.value p)) (d : drop x n=redirect c s) :
    drop (steps x 770) (n+1064)=join (read i p c) s := by
  obtain ⟨r,t⟩ := Quartet.Port.readPair h d
  obtain ⟨q,e⟩ := Restart.charge (by omega) r t
  rw [show (true != Quartet.Port.both (Quartet.Positive.Weight.value p))=p by cases p <;> rfl] at q
  have u := Rotor.launch (by omega) q e
  rw [←steps_add,←steps_add,show n+92+713+259=n+1064 by omega] at u
  exact u

def second (z : List Bool) (b : Bool) (g : List Control.Act) (a : Query) (u : Quartet.Positive.Bits)
    (k : Nat) (c : Bool) :=
  let v := answer z b g a
  read (count z.length g v+tally u v k) (parity u v k) c

def reload (z : List Bool) (b : Bool) (g : List Control.Act) (a : Query)
    (u : Quartet.Positive.Bits) (k : Nat) (c : Bool) (s : Tape) :=
  patch z b g a u k (redirect c s)

variable (z : List Bool) (b : Bool) (g : List Control.Act) (a : Query)
  (u : Quartet.Positive.Bits) (k : Nat) (c : Bool) (s : Tape)

theorem again :
    drop (steps (reload z b g a u k c s) (date z.length g k+770))
      (site z.length g k+1064)=join (second z b g a u k c) s := by
  obtain ⟨h,d⟩ := launch z b g a u k (redirect c s)
  rw [steps_add]
  exact send h d

theorem operate (gs : List Control.Act) :
    let y := reload z b g a u k c (Control.load gs s)
    drop (steps y (date z.length g k+770+Control.ticks gs))
      (site z.length g k+1064+Control.width gs)=join
        (Control.run gs (second z b g a u k c)) s := by
  dsimp only
  rw [steps_add]
  exact Control.execute (by omega) (again z b g a u k c _)

theorem tablesAgain (fs : List Control.Table) :
    let y := reload z b g a u k c (Control.load (Control.script fs) s)
    drop (steps y (date z.length g k+770+2976*fs.length))
      (site z.length g k+1064+4392*fs.length)=join
        (Control.apply fs (second z b g a u k c)) s := by
  have h := operate z b g a u k c s (Control.script fs)
  rw [Control.semantics,(Control.geometry fs).1,(Control.geometry fs).2] at h
  exact h

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal.Shade.Latch.Rotor.Decision.Drive.Feed.Weighted
