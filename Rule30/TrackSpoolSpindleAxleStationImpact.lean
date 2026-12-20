import Rule30.TrackSpoolSpindleAxleStationEdit

/-!
Changing the generated bit itself controls the subsequent all-time
alarm. In particular a flipped 1 cannot leave a later false positive.
The test concerns the very same cap and initial counter encoding.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Station
open HiddenTile.Ivy.Fifo (Word)
open Watch.Four.Rail.Fifo.Compact
open Ruler (frame)
set_option maxHeartbeats 1400000
set_option maxRecDepth 5700

def Impact (x : Row) (u : Nat) (p : Int) (b : Bool) :=
  let y := run x u
  y p=b ∧ (reports x ↔ b=true) ∧
  ∀d : Bool,
    let z := HiddenTile.Cascade.set y p d
    z p=d ∧ (∀i,i≠p → z i=y i) ∧ (reports z ↔ d=true)
def address (P : Word) (r m n q : Nat) :=
  cell (edge P r m) (Reel.site (-8) r q) (date P r m) (Reel.tick r q) n

variable {P w : Word} {q a r n : Nat} {D : Reel.Plan}

theorem cause (l : 2^r∣a) (o : Burst.odd a r=true) (g : P[q]?=some true) :
    Impact (source P r D a n w) (Reel.tick r q)
      (address P r D.width n q) (Tap.bit w a) := by
  have m := Reel.inside _ g
  have p := connection (D:=D) (w:=w) a l o g
  have t : Reel.tick r q≤date P r D.width := by
    unfold Reel.tick Reel.advance Reel.date date ticks
    omega
  have j : edge P r D.width≤Reel.site (-8) r q := by
    unfold edge line Reel.span Reel.site Reel.start axis Reel.line
    omega
  have e := aligned P r D.width
  have b := (exterior (D:=D) (w:=w) a l o g).1
  refine ⟨?_,result l o g,?_⟩
  · rw [source,canonical,address,free (l:=by
      unfold cell cutoff point
      have := e.2
      omega),cell,show edge P r D.width+point (date P r D.width) n-↑(Reel.tick r q)+
        (Reel.site (-8) r q+6+↑(Reel.tick r q)-
          (edge P r D.width+point (date P r D.width) n))=Reel.site (-8) r q+6 by omega]
    exact p.1
  intro d
  refine ⟨if_pos rfl,fun i z=>if_neg z,?_⟩
  exact (enter (n:=n) e t j b (p.2.2 d).2.2).result

theorem selected (h : P[0]?=some true) (w : Word) (f : Reel.Mask) (j n : Nat) :
    Impact (seed P w f j n) (Reel.tick (Pass.depth w) 0)
      (address P (Pass.depth w) (P.length+1) n 0) (Tap.signal w j) := by
  obtain ⟨l,o⟩ := Tap.accepted w j
  exact cause (D:=Reel.echo P (Pass.depth w) f) l o h

namespace Fixed
open DoubleRelay.Bobbin

def Target (P w : Word) (n : Nat) :=
  let r := Pass.depth w
  Impact (seed P w Tap.Fixed.mask Tap.Fixed.pin n) (Reel.tick r 0)
    (address P r (P.length+1) n 0) (Tap.signal w Tap.Fixed.pin)

theorem general (P : Word) (h : P[0]?=some true) (w : Word) (n : Nat) : Target P w n :=
  selected h w Tap.Fixed.mask Tap.Fixed.pin n

theorem impact (x k n : Nat) : Target Track.Fixed.P (Tap.Fixed.word x k) n :=
  general (Forecast.alphabet.program Forecast.control)
    (Herald.starts Forecast.alphabet Forecast.control)
    (Tap.Fixed.word x k) n

end Fixed
end Rule30.TrackSpool.Spindle.Axle.Station
