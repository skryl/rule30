import Rule30.MovingReelMarchCache

/-!
One physical edit at the input toggles the visible port. The transfer
uses the two ordinary 13-bit records 12d2 and 17d2. During the wait
the first fourteen cells are identical in both branches.
-/
namespace Rule30.MovingReel.March.Cache
open Drive (Command Program)
open Center.Reverse (word)

def port (b : Bool) : Nat := if b then 0x161d else 0x061d
def register (b : Bool) : Nat := if b then 0x17d2 else 0x12d2
def hidden (b phase : Bool) : Nat :=
  if b then (if phase then 0x7d8f7 else 0x598f7) else 0x798f7

def transfer (op : Bool) : Command :=
  if op then ⟨0x34b1f5a,0x14b5,0x84c001⟩ else ⟨0x3529f5a,0x14b5,0x804001⟩
def store : Command := ⟨0x2b12080,0x74,0x81c7c⟩
def keep : Command := ⟨0x3563e54,0x87,0x800023⟩
def sense : Command := ⟨0x4ad550,0x82,0x201220e⟩

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

theorem transferCheck (b op : Bool) :
    Good (transfer op) 13 13 (port b) (register (b ^^ op)) := by
  cases b <;> cases op <;> decide +kernel

theorem storeCheck (b : Bool) : Good store 13 19 (register b) (hidden b false) := by
  cases b <;> decide +kernel

theorem keepCheck (b phase : Bool) : Good keep 19 19 (hidden b phase) (hidden b (!phase)) := by
  cases b <;> cases phase <;> decide +kernel

theorem senseCheck (b phase : Bool) : Good sense 19 13 (hidden b phase) (port b) := by
  cases b <;> cases phase <;> decide +kernel

variable {p : Program} {z : Row} {i : Nat} {b op phase : Bool}

theorem At.transferStep (a : At p z i 13 (port b)) (e : p i=some (transfer op)) :
    At p z (i+1) 13 (register (b ^^ op)) :=
  a.next e (by decide) (transferCheck b op)

theorem At.storeStep (a : At p z i 13 (register b)) (e : p i=some store) :
    At p z (i+1) 19 (hidden b false) :=
  a.next e (by decide) (storeCheck b)

theorem At.keepStep (a : At p z i 19 (hidden b phase)) (e : p i=some keep) :
    At p z (i+1) 19 (hidden b (!phase)) :=
  a.next e (by decide) (keepCheck b phase)

theorem At.senseStep (a : At p z i 19 (hidden b phase)) (e : p i=some sense) :
    At p z (i+1) 13 (port b) :=
  a.next e (by decide) (senseCheck b phase)

theorem At.literal (a : At p z i 13 (port b)) : run z (26*i) (position i+12)=b := by
  have e := a.pin (by decide : 12<13)
  rw [show (↑(12:Nat):Int)=12 by decide] at e
  rw [e]
  cases b <;> rfl

theorem At.flat (a : At p z i 19 (hidden b phase)) :
    word (station z i) 0 14=0x18f7 ∧
    (phase=false → word (station z i) 0 17=0x198f7) := by
  rw [←cropped _ _ 14 19 (by decide),←cropped _ _ 17 19 (by decide),a.data]
  cases b <;> cases phase <;> decide +kernel

end Rule30.MovingReel.March.Cache
