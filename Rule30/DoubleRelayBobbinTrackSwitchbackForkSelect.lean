import Rule30.DoubleRelayBobbinTrackSwitchbackForkMount
import Rule30.DoubleRelayBobbinTrackPostReaderHeader
import Rule30.DoubleRelayBobbinTrackPostDovetail

/-! A real selected moving command supplies the first live question.
Its cause, if the command consumes an appended bit, occurs on the
same orbit. All other questions still have the full physical interface. -/
namespace Rule30.TrackChime.Switchback.Fork
open TagRelay TagRelay.Apex
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Nibble Ready code)
open Routing.Op (LeftEq)
open Beacon.Long (test)
set_option Elab.async false
set_option maxHeartbeats 1500000
open ForwardLoom.B75.Diagonal (plate cut6 branch6 read6)
open Fir (view)
open Packet (Has)
open HiddenTile.Holly.Home.Sixteen (span)
open Beacon (Blank)
open Beacon.Long (Frame)
open ForwardLoom.B75.Diagonal (cut5 branch5 read5)
variable {x y : Row} {b : Bool} {i : Nibble} {n m : Nat}

open DoubleRelay.Bobbin.Track.Post
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open HiddenTile.Ivy.Fifo (Word)
open ForwardLoom.Spur (heads)

namespace Selected
variable (p : CTS.Program) (w : Word) (k : Nat)

def supply := Cycle.install false (Reader.literal p w)

theorem header : ∀i≥(38:Int),supply p w i=Reader.east p w 38 i := by
  intro i l
  rw [supply,Cycle.east _ _ _ l]
  rfl

def source : Clock := Cycle.clock (supply p w) 17036 (Reader.period p w) 0 38
  (Cycle.active (Cycle.ready _ _)) (Nat.le_trans (by decide) (Reader.scale p w))
  (by intro i l;rw [Ruler.same (header p w) _ i l,header p w i l];exact Reader.periodic p w 38 i l)

def T := Reader.tick (source p w) p w k
def r := (source p w).tap (3*k+1)
def row := mount (source p w).x (T p w k) (r p w k)
def board := clock (source p w) (T p w k) (3*k+1)
def receiver := started (row p w k) (T p w k) (r p w k)

theorem preserved (i : Int) (l : r p w k≤i) :
    (board p w k).x i=(source p w).x i :=
  Fork.preserved (source p w).x (T p w k) (r p w k) i l

theorem literal : ∀i≥(38:Int),row p w k i=(TrackOrigin.literal p).row w (i-38) := by
  intro i l
  have t : (source p w).d=38 := rfl
  apply Eq.trans (preserved p w k i (by unfold r Clock.tap;omega))
  exact header p w i l

theorem active : Open id 0 (receiver p w k) true :=
  openMount _ _ _

variable {p w} (h : Reader.Live p w)
include h

theorem every (i : Nat) :
    Reader.bit (board p w k) p w i=heads p w i :=
  Reader.read _ h _

theorem prior {i : Nat} (l : i≤k) :
    Reader.tick (source p w) p w i=Reader.tick (board p w k) p w i ∧
    Reader.pin (source p w) p w i=Reader.pin (board p w k) p w i := by
  refine Reader.stable (source p w) h (z:=board p w k) rfl rfl i ?_
  intro j g
  refine (preserved p w k j ?_).symm
  rcases Nat.eq_or_lt_of_le l with rfl|s
  · exact g
  exact Int.le_trans (Int.le_of_lt ((source p w).decreasing (by omega : 3*i+1<3*k+1))) g

theorem captured :
    receiver p w k 224=heads p w k ∧
    T p w k=Reader.tick (board p w k) p w k ∧
    r p w k+↑(T p w k)=Reader.pin (board p w k) p w k := by
  refine ⟨?_,prior k h (Nat.le_refl _)⟩
  rw [receiver,row,launch]
  exact Reader.read _ h _

theorem generated (l : w.length≤k) :
    ∃i<k,Dovetail.written p w k i (receiver p w k 224) ∧
      Reader.tick (board p w k) p w i<T p w k ∧
      Reader.pin (board p w k) p w i<r p w k+↑(T p w k) ∧
      Reader.bit (board p w k) p w i=true := by
  obtain ⟨i,q,g⟩ := Dovetail.produced h l
  obtain ⟨v,t,z⟩ := captured k h
  have a := Reader.ordered (board p w k) h q
  rw [v]
  exact ⟨i,q,g,by rw [t];exact a.1,by rw [z];exact a.2,(every k h i).trans g.1⟩

theorem receive (d : Bool) :
    (Heard d (receiver p w k) 49403 true ↔ heads p w k=true) ∧
    (Heard d (receiver p w k) 91190 false ↔ heads p w k=false) ∧
    Open id 1 (run (receiver p w k) (if heads p w k then 124199 else 124177))
      (heads p w k) := by
  have a := ordinary (active p w k)
  dsimp only at a
  rw [show site true=224 by rfl,(captured k h).1] at a
  cases q : heads p w k <;> rw [q] at a
  · have u := a.2 d 49403 true (by decide)
    have v := a.2 d 91190 false (by decide)
    exact ⟨u.trans (by decide),v.trans (by decide),a.1⟩
  have u := a.2 d 49403 true (by decide)
  have v := a.2 d 91190 false (by decide)
  exact ⟨u.trans (by decide),v.trans (by decide),a.1⟩

end Selected

end Rule30.TrackChime.Switchback.Fork
