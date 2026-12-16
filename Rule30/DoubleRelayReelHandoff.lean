import Rule30.DoubleRelayReelThreeWrite
import Rule30.ForwardLoomCarouselFeedback

/-!
All five reachable output packets of the Carousel Rule 110 gate fit one
physical adapter. The two carried operands and the newly computed bit
become the three raw consecutive sites of Three. No further operand
arrivals are required.
-/
namespace Rule30.DoubleRelay.Reel.Handoff
open HiddenTile.Holly ForwardLoom.Carousel
open Routing (Op)
open Routing.Op (LeftEq readied)
open Recurrent (frame)
open Plan.Packed (join)
set_option Elab.async false

def wire : Op := ⟨15,24,16738796,13⟩
def align := keys "0000000220000100"
def ready := load align (wire.load Three.west)
def hand (x : Row) := wire.turn (frame x 24)
def phase (a b c : Bool) := apply align (entry (bits b c (rule a b c)))
def output (a b c : Bool) : Three.State := (b,c,rule a b c)

variable {x : Row} {a b c : Bool}

theorem costAlign : cost align=24 := by decide +kernel
theorem safe : wire.Safe := by constructor <;> decide +kernel

private theorem room (a b c : Bool) : 9≤width (phase a b c) := by decide +revert +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 5000 in
private theorem cases8 (a b c : Bool) : Check (24+width (phase a b c))
    (join 1 24 16738796 (data (phase a b c))) 15 11 (Three.code (output a b c)) 8 := by
  unfold Check
  decide +revert +kernel

theorem landed (h : Held x (wire.load Three.west) (phase a b c)) :
    Three.Live (wire.turn x) (output a b c) := by
  obtain ⟨l,r⟩ := readied safe h.base
  have z : Rule30.Packet.Has x (-24) 24 16738796 := l
  have w := room a b c
  have p := Reel.checked (z.append h.word) (cases8 a b c) (by omega)
  refine ⟨r,?_⟩
  intro i hi
  rw [p i hi]
  change run x 15 (-24+↑(15:Nat)+i)=run x 15 (0+i+(15:Int)-24)
  congr 1
  omega

theorem transfer (h : Packet x ready (bits b c (rule a b c))) :
    Three.Live (hand x) (output a b c) := by
  unfold ready at h
  have g := Held.step h
  rw [costAlign] at g
  exact landed g

theorem raw (x : Row) (j : Int) : hand x j=run x 327 (j-153) := by
  change run (frame x 24) 15 (j+(15:Int)-24)=run x (13*24+15) (j-153)
  unfold frame
  rw [Recurrent.translate,run_add]
  congr 1
  omega

theorem connect (h : Packet x (load gate ready) (bits a b c)) :
    Three.Live (hand (frame x 1767)) (output a b c) :=
  transfer (result h)

/-- The four-contact test on each incoming digit is inherited unchanged.
Each chosen triple leads to its own valid entire recurring trajectory. -/
theorem diagnostic (h : Packet x (load gate ready) (bits a b c)) (u v w : Bool) :
    Three.Live (hand (trial x b c u v w)) (output u v w) :=
  transfer (allEight h u v w)

theorem edited (h : Packet x (load gate ready) (bits a b c)) (u v w : Bool) (n : Nat) :
    Three.read (Three.frame (hand (trial x b c u v w)) n)=Three.states (output u v w) n :=
  ((diagnostic h u v w).again n).here.read

theorem ordinary (h : Packet x (load gate ready) (bits a b c)) :
    trial x b c a b c=frame x 1767 := by
  rw [gate,load.add,load.add,load.add] at h
  rw [trial,unchanged h,unchanged (rotateBit h),unchanged (rotateBit (rotateBit h)),
    ← Recurrent.frame_add,← Recurrent.frame_add,← Recurrent.frame_add]

end Rule30.DoubleRelay.Reel.Handoff
