import Rule30.LampStopBorrowBellEighteenSigned
import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatGuardSignal

/-!
One supplied snapshot of the eight-phase source per board.
The detector on each board is local and autonomous. Choosing a
later snapshot remains an external operation.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Chime.Sample
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Watch.Four.Rail.Fifo.Compact
open Rule30.LampStop.Borrow.Bell
set_option maxHeartbeats 3500000
set_option maxRecDepth 8800
set_option Elab.async false

def direct : ListOf := [((3,false),1),((0,false),0)]

theorem logic : safe direct ∧ ∀d,test direct d=d := by
  constructor <;> intro d <;> cases d <;> decide +kernel

def load (P w : Word) (f : Reel.Mask) (j : Nat) :=
  tape (Meter.origin P w f j) (startTime P w) direct 1
def ring (P w : Word) := firstDate (startTime P w) 1 direct.length

theorem write {P : Word} (w : Word) (f : Reel.Mask) (j : Nat) (g : P[0]?=some true) :
    let x := load P w f j
    let i := point P w direct 1
    Rule30.run x (age w) i=Tap.signal w j ∧ reports x 0 (ring P w) (Tap.signal w j) ∧
    ∀d,trial x (age w) i d i=d ∧ (∀k,k≠i → trial x (age w) i d k=Rule30.run x (age w) k) ∧
      reports (trial x (age w) i d) (age w) (ring P w) d := by
  let D := Reel.echo P (Pass.depth w) f
  obtain ⟨p,o⟩ := Tap.accepted w j
  have q := Bank.selected (D:=D) (w:=w) p o g
  have z := live q logic.1 (show 0<1 by decide)
  simp only [logic.2] at z
  exact z

def board (x k : Nat) := load Track.Fixed.P (Tap.Fixed.word x k) Tap.Fixed.mask Tap.Fixed.pin
def initial (x k : Nat) := ring Track.Fixed.P (Tap.Fixed.word x k)

theorem high (x k t : Nat) :
    Fires (Rule30.run (board x k) t) ↔
      (∃m : Nat,t=initial x k+18*m) ∧ Forecast.high x k := by
  have z := (write (Tap.Fixed.word x k) Tap.Fixed.mask Tap.Fixed.pin
    (Herald.starts Forecast.alphabet Forecast.control)).2.1 t
  rw [Nat.zero_add] at z
  rw [←Tap.Fixed.literal]
  exact z

theorem detect (x k : Nat) :
    (∃t,Fires (Rule30.run (board x k) t)) ↔ Forecast.high x k := by
  constructor
  · rintro ⟨t,h⟩
    exact ((high x k t).mp h).2
  intro h
  exact ⟨initial x k,(high _ _ _).mpr ⟨⟨0,rfl⟩,h⟩⟩

theorem unique {x i j t u : Nat} (a : Fires (Rule30.run (board x i) t))
    (b : Fires (Rule30.run (board x j) u)) : i=j :=
  Forecast.once (((high _ _ _).mp a).2) (((high _ _ _).mp b).2)

/-- The outer quantifier chooses a different installation for each k. -/
theorem external {m : Nat} (p : Fin m → Two.Instr (Fin m)) (s : Two.Config (Fin m)) :
    (∃k t,Fires (Rule30.run (board (Universal.number p s) k) t)) ↔
      Halts (Two.step p) (Two.stopped p) s := by
  rw [←Forecast.universal p s]
  exact exists_congr (fun k=>detect _ k)

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Chime.Sample
