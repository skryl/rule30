import Rule30.TrackSpoolSpindlePortalShadeLatchRotorMemory

/-!
One new pin writes the product of the phase and the pin into the
choice of set marker. A second plate moves its negation back to
the live phase and clears the marker. Neither plate depends on the
incoming state. The second plate is also independent of the pin.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 38000000

namespace Shade.Latch.Rotor.Memory.Nand
open Five.Break (Gate)

def mark (b : Bool) : Mark := if b then 2 else 1
def patch (c : Bool) : Nat := 0xf676+8*c.toNat
def stock := train (digits "02122102") [] 10

def writeGate (c a : Bool) (m : Mark) : Gate :=
  ⟨raw (phase a) m,35,136,0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeee0000+patch c,35,raw 1 (mark (a && c)),stock⟩

def readGate (b : Bool) : Gate :=
  ⟨raw 1 (mark b),35,197,0xb374c61d994817402dee1829644351a31481dbe0245197add,35,
    raw (phase (!b)) 0,
    digits "0212210202122102021221020212210202122102021221020212210202122102021221020212210202122102021221020212100202020212122121212121212020212121"⟩

theorem low (a : Bool) (m : Mark) : (writeGate false a m).Valid := by
  unfold Five.Break.Gate.Valid
  decide +revert +kernel

theorem high (a : Bool) (m : Mark) : (writeGate true a m).Valid := by
  unfold Five.Break.Gate.Valid
  decide +revert +kernel

theorem checked (c a : Bool) (m : Mark) : (writeGate c a m).Valid := by
  cases c
  · exact low a m
  · exact high a m

theorem reset (b : Bool) : (readGate b).Valid := by
  unfold Five.Break.Gate.Valid
  decide +revert +kernel

def write (c : Bool) := (writeGate c false 0).load
def read := (readGate false).load

variable {x s : Tape} {n : Nat} {a b c : Bool} {m : Mark}

theorem record (l : 2≤n) (d : drop x n=frame (phase a) m (write c s)) :
    drop (steps x 80) (n+136)=frame 1 (mark (a && c)) s := by
  obtain ⟨h,w⟩ := Stage.unpack d
  obtain ⟨p,u⟩ := Five.Break.Gate.run (s:=s) (checked c a m) l h w
  exact combine p u

theorem recover (l : 2≤n) (d : drop x n=frame 1 (mark b) (read s)) :
    drop (steps x 136) (n+197)=frame (phase (!b)) 0 s := by
  obtain ⟨h,w⟩ := Stage.unpack d
  obtain ⟨p,u⟩ := Five.Break.Gate.run (s:=s) (reset b) l h w
  exact combine p u

theorem go (l : 2≤n) (d : drop x n=frame (phase a) m (write c (read s))) :
    drop (steps x 216) (n+333)=frame (phase (!(a && c))) 0 s := by
  rw [show 216=80+136 by rfl,steps_add,show n+333=n+136+197 by rfl]
  exact recover (by omega) (record l d)

end Shade.Latch.Rotor.Memory.Nand
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
