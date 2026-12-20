import Rule30.TrackSpoolSpindleAxleDialMeterEventChange
import Rule30.TrackSpoolSpindleAxleDialMeterFixed

/-!
Observation from tick zero. For every intervention the detector is
quiet until the edit, then its first result is given by the changed
computation. The same translated initial row has its first signal
on ordinary sites t through t+9 without any edit.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter
open Ruler (frame)
open Bank (Boot)
open Watch.Four.Rail.Fifo.Compact
open DoubleRelay.Bobbin
set_option maxHeartbeats 1500000
set_option maxRecDepth 6400
set_option Elab.async false

def Scan (x : Row) (T : Nat) (s : ListOf) (b : Bool) :=
  let j := address T s.length
  Located (view x (j-36)) (arrive T s b+27) (mod4 (count s b)) (value s b) ∧
  ∀p e w,s=p++e::w →
    let v := p++flipped e::w
    let u := dateAt T p b+821
    Quiet x j u ∧ First (altered x T p b) j (arrive T v b-u+27) (mod4 (count v b)) (value v b)

variable {x : Row} {T L : Nat} {b : Bool}

theorem scan (h : Boot x T L b) (y : Row) (s : ListOf) :
    Scan (prepared x y T s) T s b := by
  refine ⟨located h y s,?_⟩
  intro p e w g
  subst s
  have v := firstChange h y p e w
  have l : (p++flipped e::w).length=(p++e::w).length := by simp
  dsimp only at v
  rw [l] at v
  refine ⟨?_,v⟩
  have r : dateAt T p b+821<arrive T (p++e::w) b := by
    rw [arrive,(paths p e w).1,(scoring _ _ _ _ _).2.1,(factors T p e w b).2.2.2.1]
    omega
  exact fun i q=> (occurs h y (p++e::w)).1 i (by omega)

theorem scanned (x : Nat) (s : ListOf) :
    Full Track.Fixed.P (Forecast.word x) Tap.Fixed.mask Tap.Fixed.pin s ∧
    ∃T,Execute (Fixed.board x s) T s (Tap.Fixed.stepBit x 0) ∧
      Scan (Fixed.board x s) T s (Tap.Fixed.stepBit x 0) := by
  have g := (Fixed.start x s).1
  let P := Track.Fixed.P
  let w := Forecast.word x
  let D := Reel.echo P (Pass.depth w) Tap.Fixed.mask
  obtain ⟨l,o⟩ := Tap.accepted w Tap.Fixed.pin
  have h := Bank.selected (D:=D) (w:=w) l o (Herald.starts Forecast.alphabet Forecast.control)
  exact ⟨g,_,g.2.2.2.2,scan h.boot (fun _=>false) s⟩

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter
