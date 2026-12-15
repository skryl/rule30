import Rule30.RoutingTape

/-! Four directly visible bits in nine cells. The three most recent admissions
move through the packet while the fourth is a persistent parity register.
The register changes on a rising edge of the two older admissions. -/
namespace Rule30.ForwardLoom.Braid
open Routing (Op)
open Packet (Has)

structure State where
  latch : Bool
  old : Bool
  mid : Bool
  pin : Bool
deriving DecidableEq, Repr

def State.index (s : State) :=
  8*s.latch.toNat+4*s.old.toNat+2*s.mid.toNat+s.pin.toNat

def State.word (s : State) : Nat :=
  [210,211,134,135,18,19,6,7,402,403,454,455,274,275,262,263][s.index]!

def State.tick (s : State) (mask : Bool) : State :=
  ⟨s.latch ^^ ((!s.old) && s.mid),s.mid,s.pin,s.pin ^^ mask⟩

def State.reset (d b : Bool) : State := ⟨d,false,false,b⟩

def read (x : Row) : State := ⟨x 8,!x 7,x 2,x 0⟩
def Block (x : Row) (s : State) := Has x 0 9 s.word
def cmd (m : Bool) : Op := ⟨8,14,1180+m.toNat,7⟩

set_option maxHeartbeats 5000000

theorem safe (m : Bool) : (cmd m).Safe := by
  refine ⟨by cases m <;> decide,by cases m <;> decide,?_⟩
  cases m <;> decide +kernel

theorem step (s : State) (m : Bool) : ∀e : Fin 4,
    (cmd m).gate 9 s.word (s.tick m).word e.val=true := by
  have a : ∀w x y z m : Bool, ∀e : Fin 4,
      (cmd m).gate 9 (State.word ⟨w,x,y,z⟩) ((State.mk w x y z).tick m).word e.val=true :=
    by decide +kernel
  exact a _ _ _ _ _

theorem Block.bits {x : Row} {s : State} (h : Block x s) : read x=s := by
  have a : ∀w x y z : Bool, let u := State.word ⟨w,x,y,z⟩
      State.mk (u.testBit 8) (!(u.testBit 7)) (u.testBit 2) (u.testBit 0)=⟨w,x,y,z⟩ :=
    by decide +kernel
  have h8 := h 8 (by decide)
  have h7 := h 7 (by decide)
  have h2 := h 2 (by decide)
  have h0 := h 0 (by decide)
  change s.word.testBit 8=x 8 at h8
  change s.word.testBit 7=x 7 at h7
  change s.word.testBit 2=x 2 at h2
  change s.word.testBit 0=x 0 at h0
  rw [read,←h8,←h7,←h2,←h0]
  exact a _ _ _ _

end Rule30.ForwardLoom.Braid
