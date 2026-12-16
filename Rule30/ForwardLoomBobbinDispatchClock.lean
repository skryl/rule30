import Rule30.ForwardLoomBobbinDispatchParity
import Rule30.ForwardLoomBraidBell110BobbinExternal

namespace Rule30.ForwardLoom.Bobbin.Dispatch
open Rule30.HiddenTile.Ivy.Fifo (Word line)
open Quad.Glider.Courier
open Cable
open Ruler (frame)
open Rotor.Front.Pair.Compass.Queue

/-! On the same orbit, the optional moving reader takes the
compressed input as calibration data. The actual detector uses
neither this data nor the clock's observation schedule. -/

def header (n : Nat) := start n+46

theorem clockTop (q : Bool) (ops : List Op) :
    Fast.Top (board q ops) (header ops.length) Port.header := eastern q ops

theorem room (n : Nat) : Flare.site 0≤header n := by
  unfold header start
  rw [Oscillator.coordinate]
  unfold Flare.site tempo contact
  omega

def clock (q : Bool) (ops : List Op) : Fast.Clock where
  x := board q ops
  d := header ops.length
  P := 256
  E := Binary.age 0 (tape q ops)
  H := by
    have h := (clockTop q ops).returns (k:=0) (P:=256) (by rw [Port.beats])
    simpa using h
  B k := (header ops.length-Flare.inspect (Flare.site 0) (2^(8+k))).toNat
  L k := by
    have a := room ops.length
    have g := Flare.interior (Flare.site 0) (2^(8+k))
    rw [show 256=2^8 by decide,←Nat.pow_add,show header ops.length-↑(header ops.length-
      Flare.inspect (Flare.site 0) (2^(8+k))).toNat=Flare.inspect (Flare.site 0) (2^(8+k)) by omega]
    exact (timed q ops).correct.1.armed.1.changed _

theorem loaded (q : Bool) (ops : List Op) : Binary.Loaded (clock q ops) source := by
  apply Eq.trans _ Port.contents
  unfold Binary.table
  apply congrArg List.ofFn
  funext i
  dsimp only [clock]
  exact clockTop q ops i.val

theorem program (q : Bool) (ops : List Op) (t : Nat) :
    Binary.table (clock q ops) 21 ((clock q ops).row t)=Port.program :=
  Binary.read _ (loaded q ops) t

theorem visit (q : Bool) (ops : List Op) (k t : Nat) :
    Port.Visit (clock q ops) k t ↔
      Flare.Focus.Path.live source (tape q ops) k ∧ t=Binary.elapsed source (tape q ops) k :=
  Port.exactVisit (loaded q ops) rfl

theorem stop (q : Bool) (ops : List Op) (k t : Nat) :
    Port.Stop (clock q ops) k t ↔
      Port.FirstEmpty (tape q ops) k ∧ t=Binary.elapsed source (tape q ops) k :=
  Port.exactStop (loaded q ops) rfl

theorem correspondence (q : Bool) (ops : List Op) :
    reports (board q ops) ↔ ∃k t,Port.Stop (clock q ops) k t := by
  rw [decision]
  constructor
  · intro h
    obtain ⟨k,a⟩ := Port.firstExists (tape q ops) h
    exact ⟨_,_,(stop q ops k _).mpr ⟨a,rfl⟩⟩
  rintro ⟨k,t,h⟩
  exact ⟨_,((stop _ _ _ _).mp h).1.2⟩

end Rule30.ForwardLoom.Bobbin.Dispatch
