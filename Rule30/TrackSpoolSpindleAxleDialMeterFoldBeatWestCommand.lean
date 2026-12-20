import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatWestLoad

/-!
A generated next-letter bit chooses count direction. The two lower
table inputs are controlled by one common suffix in both cases.
A separate one-site test changes the sign without changing either
starting digit. Every window below uses ordinary physical coordinates.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West
open Rule30.Transit.West
open Carrier (ray)
open Ruler (frame)
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Watch.Four.Rail.Fifo.Compact
set_option maxRecDepth 6800
set_option maxHeartbeats 3300000
set_option Elab.async false

def command (d q : Bool) := invert ++ preset d q
def firstTime (n : Nat) := loadedAt n invert

structure Command (x : Row) (n t : Nat) (p : Int) (b d q : Bool) : Prop where
  generated : Rule30.run x t p=b
  early : t<n
  actual : Initialized x (firstTime n) b d q
  compare : ∀v,Guard.trial x t p v p=v ∧
    (∀i,i≠p → Guard.trial x t p v i=Rule30.run x t i) ∧
    Initialized (trial x t p v n) (firstTime 0) v d q

variable {x : Row} {P : Word} {t n m : Nat} {b d q : Bool} {p : Int}

theorem Impact.controls (h : Impact x Guard.sense (command d q) b t p n) (s : 4∣n) :
    Command x n t p b d q := by
  have a := h.live.load s
  rw [restore] at a
  refine ⟨h.raw,h.before,a,?_⟩
  intro v
  obtain ⟨l,r,g⟩ := h.edited v
  have e := (g.atZero s).load (by decide)
  rw [restore] at e
  exact ⟨l,r,e⟩

theorem Command.table (h : Command x n t p b d q) (f : Fin 256) :
    let s := moment (firstTime n) 0
    let j := Panel.site f-↑s
    Rule30.run x s j=Panel.eval f b d q ∧
    ∀v,Rule30.run (Guard.trial x t p v) (s-t) j=Panel.eval f v d q := by
  refine ⟨h.actual.gates f,?_⟩
  intro v
  have z := (h.compare v).2.2.gates f
  let k := moment (firstTime 0) 0
  have e : moment (firstTime n) 0=n+k := by
    unfold k moment poll firstTime loadedAt;omega
  change ray _ k _=_ at z
  rw [ray,trial,Guard.probe,frame,←run_add] at z
  rw [e,show n+k-t=n-t+k by have:=h.early;omega]
  rw [show -(n:Int)+(Panel.site f-↑k)-↑k+↑k=Panel.site f-↑(n+k:Nat) by omega] at z
  exact z

theorem selected (w : Word) (f : Reel.Mask) (j : Nat) (g : P[0]?=some true)
    (l : 0<m) (d q : Bool) :
    Command (build P w f j Guard.sense m (command d q))
      (date (Guard.startTime P w) m Guard.sense.length)
      (Guard.age w) (point P w Guard.sense m) (Tap.signal w j) d q := by
  let D := Reel.echo P (Pass.depth w) f
  obtain ⟨a,c⟩ := Tap.accepted w j
  have h := Bank.selected (D:=D) (w:=w) a c g
  have z := (across h.boot m Guard.sense (Guard.logic.1 _)).1
  have s : 12∣epoch (Guard.startTime P w) m Guard.sense.length := z
  exact (observed w f j g Guard.logic.1 l (command d q)).controls (by unfold date;omega)

namespace Fixed

theorem controls (x k : Nat) (l : 0<m) (d q : Bool) :
    let w := Tap.Fixed.word x k
    Command (board x k Guard.sense m (command d q))
      (contact x k Guard.sense m) (Guard.age w) (point Track.Fixed.P w Guard.sense m)
      (Tap.Fixed.stepBit x k) d q :=
  selected (Tap.Fixed.word x k) Tap.Fixed.mask Tap.Fixed.pin
    (Herald.starts Forecast.alphabet Forecast.control) l d q

end Fixed
end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West
