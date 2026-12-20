import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatGuardImpact
import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatGuardFixed

/-!
A single physical source edit controls the whole continuation on
a fixed eight-phase snapshot. A short signed list illustrates this
with an exact once-or-never stationary detector for a source bit.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard
open LampStop.Borrow.Toggle hiding Word
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Watch.Four.Rail.Fifo.Compact
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
set_option Elab.async false

def age (w : Word) := Reel.tick (Pass.depth w) 0
def point (P w : Word) (u : ListOf) (m : Nat) :=
  pin (Bank.probe P (Pass.depth w) (P.length+1) 0) (age w) (bias (startTime P w) u.length m)
def sense : ListOf := [((12,false),1),((0,false),0)]

variable {P : Word} {x : Row} {u : ListOf} {m r : Nat} {b : Bool}

theorem observed (w : Word) (f : Reel.Mask) (j : Nat) (g : P[0]?=some true)
    (s : safe u) (l : 0<m) (y : Row) :
    Impact (build P w f j u m y) y u (Tap.signal w j) (age w) (point P w u m)
      (date (epoch (startTime P w) m u.length)) := by
  let D := Reel.echo P (Pass.depth w) f
  obtain ⟨p,o⟩ := Tap.accepted w j
  have q := Bank.selected (D:=D) (w:=w) p o g
  exact impact q s y l

theorem Fixed.impact (x k : Nat) (s : safe u) (l : 0<m) (y : Row) :
    let w := Tap.Fixed.word x k
    Impact (board x k u m y) y u (Tap.Fixed.stepBit x k) (age w)
      (point Track.Fixed.P w u m) (contact x k u m) :=
  observed (Tap.Fixed.word x k) Tap.Fixed.mask Tap.Fixed.pin
    (Herald.starts Forecast.alphabet Forecast.control) s l y

theorem one (h : Contact.Landed x (Contact.program [.read]) b r) (t : Nat) :
    Probe.detector.fires (Rule30.run x t) ↔ t=r+193 ∧ b=true := by
  have q := h.raw 0 (by decide)
  rw [h.finite]
  constructor
  · rintro ⟨n,l,g,_,w⟩
    have z : n=0 := by simp at l;omega
    subst n
    exact ⟨by omega,q.symm.trans w⟩
  rintro ⟨l,a⟩
  exact ⟨0,by decide,by omega,rfl,q.trans a⟩

theorem logic : safe sense ∧ ∀d,test sense d=(!d) := by
  constructor
  · intro d;cases d <;> decide
  intro d;cases d <;> decide

theorem Impact.detection {p : Int} {t : Nat}
    (h : Impact x (Contact.program [.read]) sense b t p r) :
    Rule30.run x t p=b ∧
    (∀n,Probe.detector.fires (Rule30.run x n) ↔ n=r+193 ∧ b=false) ∧
    ∀d,trial x t p d p=d ∧ (∀i,i≠p → trial x t p d i=Rule30.run x t i) ∧
      ∀n,Probe.detector.fires (Rule30.run (trial x t p d) n) ↔ n+t=r+193 ∧ d=false := by
  refine ⟨h.input,fun n=>?_,fun d=>⟨(h.causes d).1,(h.causes d).2.1,fun n=>?_⟩⟩
  · rw [one h.sent,logic.2,(by decide : ∀b : Bool,(!b)=true ↔ b=false)]
  rw [one (h.causes d).2.2,logic.2,(by decide : ∀b : Bool,(!b)=true ↔ b=false)]
  have := h.before
  constructor <;> rintro ⟨f,g⟩ <;> exact ⟨by omega,g⟩

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard
