import Rule30.DoubleTapeProbeDriveWindow
import Rule30.CompassPrefixes

/-! Three-bit arithmetic with a one-site direction pin. A common
encoding at a 1024-tick rate supports both persistent and
alternating directions. A second persistent mode takes 256 ticks. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Drive.Octet
open Ruler
open Rule30.Rotor.Front.Pair.Compass.Port.Wake.Prefix (steps steps_eq)
set_option Elab.async false

abbrev Mode := Fin 3
abbrev Digit := Fin 8

def fast : Mode := 0
def steady : Mode := 1
def alternate : Mode := 2

def carrier (m : Mode) := [8314689,1304449,1188897][m.val]!
def entry (m : Mode) := [4760702,1869054,1956830][m.val]!
def period (m : Mode) := if m=fast then 256 else 1024
def direction (m : Mode) (b : Bool) := if m=alternate then !b else b
def move (b : Bool) (d : Digit) : Digit :=
  ⟨(d.val+if b then 1 else 7)%8,by omega⟩

def code (m : Mode) (d : Digit) :=
  [[0,9,4,14,1,8,5,15],[2,11,7,12,3,10,6,13],[2,11,5,12,3,10,4,13]][m.val]![d.val]!
def low (m : Mode) (d : Digit) :=
  [[15,6,11,3,14,7,10,2],[13,4,9,0,12,5,8,1],[13,4,10,0,12,5,11,1]][m.val]![d.val]!

def body (m : Mode) (d : Digit) := 64*entry m+16+low m d
def input (m : Mode) (b : Bool) (d : Digit) := body m d ||| if b then 0 else 32
def word (m : Mode) (b : Bool) (d : Digit) := 64*carrier m+48*b.toNat+code m d

def Ready (x : Row) (m : Mode) (b : Bool) (d : Digit) :=
  Front.Packed x (-6) (input m b d)
def Running (x : Row) (m : Mode) (b : Bool) (d : Digit) :=
  Front.Packed x (-6) (word m b d)

variable {x : Row} {m : Mode} {b : Bool} {d : Digit}

private theorem begins (m : Mode) (b : Bool) (d : Digit) :
    E (input m b d)=word m b d := by decide +revert +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1200000 in
private theorem returns (m : Mode) (b : Bool) (d : Digit) :
    steps (word m b d) (period m-1)=input m (direction m b) (move b d) := by
  decide +revert +kernel

theorem Ready.start (a : Ready x m b d) : Running (frame x 1) m b d := by
  have g := Front.Packed.next a
  rw [begins] at g
  exact g

theorem Running.returned (a : Running x m b d) :
    Ready (frame x (period m-1)) m (direction m b) (move b d) := by
  have g := Front.Packed.after a (period m-1)
  rw [←steps_eq,returns] at g
  exact g

theorem Ready.step (a : Ready x m b d) :
    Ready (frame x (period m)) m (direction m b) (move b d) := by
  have h := a.start.returned
  rw [←Ruler.add,show 1+(period m-1)=period m by unfold period;split <;> decide] at h
  exact h

theorem Running.step (a : Running x m b d) :
    Running (frame x (period m)) m (direction m b) (move b d) := by
  have h := a.returned.start
  rw [←Ruler.add,show period m-1+1=period m by unfold period;split <;> decide] at h
  exact h

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Drive.Octet
