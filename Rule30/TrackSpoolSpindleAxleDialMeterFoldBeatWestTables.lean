import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatWestPanel

/-!
One fixed address per truth table. The same row supplies all
256 outputs every four ticks. Address selection is a description
of the result, not a programmable multiplexer.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West
open Carrier (ray)
set_option maxRecDepth 6000
set_option maxHeartbeats 2900000

variable {x : Row} {s t : Nat} {b q d : Bool}

theorem Gauge.tables (h : Gauge x s) (a : Known (ray x s) (shaft b q d)) (f : Fin 256) :
    ray x (s+4096) (Panel.site f)=Panel.eval f b (b == d) q := by
  have e := (h.run a 4096).narrow (Panel.propagated b q d)
  have w := Panel.check f
  exact (e _ w.2.1).symm.trans (w.2.2 b q d)

theorem Panel.range (f : Fin 256) : 527≤site f ∧ site f≤2155 := by
  obtain ⟨l,u,_⟩ := check f
  unfold site;omega

theorem Gauge.sources (h : Gauge x s) (a : Known (ray x s) (shaft b q d)) :
    let r := s+4096
    ray x r 15=b ∧ slow x r=(b == d) ∧ fast x r=q := by
  have e := (h.run a 4096).narrow (Panel.propagated b q d)
  have g : ∀b q d,(Panel.body b q d).testBit 0=b ∧
      (Panel.body b q d).testBit 163=(b == d) ∧ (Panel.body b q d).testBit 36=q := by
    decide +kernel
  obtain ⟨i,j,k⟩ := g b q d
  exact ⟨(e 0 (by dsimp only;decide)).symm.trans i,(e 163 (by dsimp only;decide)).symm.trans j,
    (e 36 (by dsimp only;decide)).symm.trans k⟩

def moment (t k : Nat) := poll t k+4096

theorem Fan.panel (h : Fan x t false b) (k : Nat) :
    let r := moment t k
    let j := visit t k
    r=j+4000 ∧ ray x r 15=b ∧ slow x r=slow x j ∧ fast x r=fast x j ∧
    ∀f:Fin 256,ray x r (Panel.site f)=Panel.eval f b (slow x j) (fast x j) := by
  obtain ⟨q,d,z⟩ := h.motion k
  have g := h.atPoll k
  have u := g.sources z
  have a := g.line z
  dsimp only [visit,moment]
  rw [a.1,a.2]
  exact ⟨by omega,u.1,u.2.1,u.2.2,g.tables z⟩

theorem Fan.simultaneous (h : Fan x t false b) (k : Nat) (f : Fin 256) :
    let r := moment t k
    ray x r (Panel.site f)=Panel.eval f (ray x r 15) (slow x r) (fast x r) := by
  obtain ⟨_,u,a,c,p⟩ := h.panel k
  dsimp only
  rw [u,a,c,p]

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West
