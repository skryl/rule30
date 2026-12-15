import Rule30.ForwardPulseSync

/-!
Each command stays 64 rear timing units behind the one-pair
schedule. When an appendant increases the rear unit, the next
wait compensates by a fixed multiple of the old unit. The program
and current reading determine that multiplier.
-/
namespace Rule30.ForwardPulse
open Ruler (frame)
open Rotor.Front.Pair.Compass
open Queue (panel code data limit production)
open Pulse (Word)
open CTS (Program)
open ForwardSlice (Device device)
open ForwardDelay (beat view along)

def Clock.extra (c : Clock) (d : Device) (b : Bool) :=
  64*(2^(d.room (3*c.index) b)-1)*c.rear

def Rig.shifted (s : Rig) (d : Device) (a : Nat) (b : Bool) : Rig :=
  ⟨s.clock.next d b,frame s.reading.scene (s.clock.wait d a b+s.clock.extra d b)⟩

/-- This proof coordinate expresses the synchronization shift as
whole multiples of 16 front units. It is never measured. -/
def lag (a : Nat) (w : Word) := a+4*2^(3*w.length)

def delayed (p : Program) (k a : Nat) (w : Word) :=
  event p k (lag a w) w

theorem growth (c : Clock) (d : Device) (b : Bool) :
    release c.rear+c.extra d b=release (c.next d b).rear := by
  let u := 2^(d.room (3*c.index) b)
  have q : 1+(u-1)=u := by have : 0<u := Nat.two_pow_pos _;omega
  change 64*c.rear+64*(u-1)*c.rear=64*(u*c.rear)
  have y := congrArg (· * c.rear) q
  simp only [Nat.add_mul,Nat.one_mul] at y
  rw [Nat.mul_assoc 64 (u-1),←Nat.mul_add,y]

theorem offset (p : Program) (j a : Nat) (w : Word) :
    opening (lag a w) (beat p j)=release (beat p (limit j w))+opening a (beat p j) ∧
    closing (lag a w) (beat p j)=release (beat p (limit j w))+closing a (beat p j) := by
  rw [limit,ForwardDelay.scaled]
  simp only [opening,closing,lag,release,Nat.mul_add,Nat.add_mul,Nat.mul_assoc]
  omega

theorem shiftedTime (p : Program) (j a : Nat) (b : Bool) (w : Word) :
    let c := shape p j (b::w)
    closing (lag a (b::w)) (beat p j)+(c.wait (device p) a b+c.extra (device p) b)=
      (panel p).P*Queue.cost p j b w+
        opening (lag a (w++production p j b)) (beat p (j+3)) := by
  have z := growth (shape p j (b::w)) (device p) b
  rw [grow] at z
  have y := delay p j a b w
  dsimp only
  rw [(offset p j a (b::w)).2,(offset p (j+3) a _).1]
  simp only [show ∀ j v, (shape p j v).rear=beat p (limit j v) from fun _ _ => rfl] at z
  omega

theorem resumed (p : Program) (j a : Nat) (b : Bool) (w : Word) (i : Int) :
    let c := shape p j (b::w)
    frame (view (Queue.install p j (b::w)) (closing (lag a (b::w)) (beat p j)) i)
      (c.wait (device p) a b+c.extra (device p) b)=
      view (Queue.install p (j+3) (w++production p j b))
        (opening (lag a (w++production p j b)) (beat p (j+3))) i := by
  dsimp only
  rw [along,shiftedTime,←Queue.result]
  funext u
  rw [view,view,Ruler.add]
  rfl

theorem continuing (p : Program) (k a : Nat) (b : Bool) (w : Word) :
    (delayed p k a (b::w)).shifted (device p) a b=
      delayed p (k+1) a (w++production p (3*k) b) := by
  rw [delayed,event,Rig.shifted,Rig.reading]
  simp only [show (shape p (3*k) (b::w)).front=beat p (3*k) from rfl,
    full p (3*k) (lag a (b::w)) b w (position p k),grow,resumed,delayed,event,
    Nat.mul_succ,anchor,show base p (k+1)=(panel p).distance (3*k+3)/2 from rfl]

theorem start (p : Program) (a : Nat) (w : Word) :
    arm (device p) a (beat p (limit 0 w)) (frame ((code p).row w) (release (beat p (limit 0 w))))=
      delayed p 0 a w := by
  rw [delayed,←beginEvent,arm,arm,revert,ForwardSlice.period]
  have z := (offset p 0 a w).1
  rw [show beat p 0=(panel p).P by simp [beat]] at z
  rw [z]

end Rule30.ForwardPulse
