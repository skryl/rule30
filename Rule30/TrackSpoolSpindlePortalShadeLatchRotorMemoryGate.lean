import Rule30.TrackSpoolSpindlePortalShadeLatchRotorMemory

/-!
The comparator and the conditional rotation have the same length,
elapsed time and boundary trace. They recover the same 35-ray
format as the controlled complement. A set marker can have either
of two physical representations on input and on output.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 9700
set_option maxHeartbeats 22000000

namespace Shade.Latch.Rotor.Memory
open Five.Break (Gate)

inductive Cmd where
  | flip
  | toggle
  | order
  | turn
  deriving DecidableEq

/-- The first component is a phase bit and the second a marker bit. -/
abbrev Bits := Bool × Bool

def Cmd.eval : Cmd → Bits → Bits
  | .flip,(a,b) => (!a,b)
  | .toggle,(a,b) => (a,a ^^ b)
  | .order,(a,b) => (a && b,a || b)
  | .turn,(a,b) => (!a && b,!a)

def Cmd.mark : Cmd → Bool → Mark → Mark
  | .flip,_,m => m
  | .toggle,a,m => if a then (if marked m then 0 else 1) else (if marked m then 2 else 0)
  | .order,a,m => if a && marked m then 1 else if a || marked m then 2 else 0
  | .turn,a,m => if a then 0 else if marked m then 1 else 2

theorem Cmd.value (c : Cmd) (a : Bool) (m : Mark) :
    marked (c.mark a m)=(c.eval (a,marked m)).2 := by
  cases c <;> decide +revert +kernel

def Cmd.output (c : Cmd) (a : Bool) (m : Mark) := (c.eval (a,marked m)).1

def Cmd.width : Cmd → Nat
  | .flip => 12
  | .toggle => 138
  | .order | .turn => 144

def Cmd.code : Cmd → Nat
  | .flip => 0xeee
  | .toggle => 0x2052e052df3f68f7e516ddde1939dbbc2ee
  | .order => 0x52df3f859cac3d518d60ea8801e4934b3ce
  | .turn => 0x52df3f859cac3d518d60ea8a4e6177c009e

def Cmd.past : Cmd → Trace
  | .flip => digits "02122102"
  | .toggle => digits "02122102021221020212210202122102021221020212210202122102021221020212210221002212002122102222"
  | .order | .turn => digits "021221020212210202122102021221020212210202122102021221020212210202122102021212102120202020212100"

def Cmd.gate (c : Cmd) (a : Bool) (m : Mark) : Gate :=
  ⟨raw (phase a) m,35,c.width,c.code,35,raw (phase (c.output a m)) (c.mark a m),c.past⟩

theorem checkFlip (a : Bool) (m : Mark) : (Cmd.flip.gate a m).Valid := by
  unfold Five.Break.Gate.Valid
  decide +revert +kernel

theorem checkToggle (a : Bool) (m : Mark) : (Cmd.toggle.gate a m).Valid := by
  unfold Five.Break.Gate.Valid
  decide +revert +kernel

theorem checkOrder (a : Bool) (m : Mark) : (Cmd.order.gate a m).Valid := by
  unfold Five.Break.Gate.Valid
  decide +revert +kernel

theorem checkTurn (a : Bool) (m : Mark) : (Cmd.turn.gate a m).Valid := by
  unfold Five.Break.Gate.Valid
  decide +revert +kernel

theorem Cmd.checked (c : Cmd) (a : Bool) (m : Mark) : (c.gate a m).Valid := by
  cases c
  · exact checkFlip a m
  · exact checkToggle a m
  · exact checkOrder a m
  · exact checkTurn a m

def Cmd.load (c : Cmd) := (c.gate false 0).load

variable {x s : Tape} {n : Nat} {m : Mark} {a : Bool}

theorem Cmd.go {c : Cmd} (l : 2≤n) (d : drop x n=frame (phase a) m (c.load s)) :
    drop (steps x c.past.length) (n+c.width)=frame (phase (c.output a m)) (c.mark a m) s := by
  obtain ⟨h,w⟩ := Stage.unpack d
  obtain ⟨p,u⟩ := Five.Break.Gate.run (s:=s) (c.checked a m) l h w
  have z : (c.gate a m).offset=c.width := by cases c <;> rfl
  have y : (c.gate a m).size=c.width+35 := by cases c <;> rfl
  rw [z] at p
  rw [y,←Nat.add_assoc] at u
  exact combine p u

end Shade.Latch.Rotor.Memory
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
