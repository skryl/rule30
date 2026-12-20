import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatWestTower

/-!
Locate the first two digits of the unbounded clock, not just two
cells with compatible sample values. The source outcome chooses
between (44,132) and (51,139).
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West
open Carrier (ray)
set_option maxRecDepth 5200
set_option maxHeartbeats 3200000

def minor (b : Bool) : Int := if b then 51 else 44
def major (b : Bool) : Int := if b then 139 else 132

variable {x : Row} {t s p k : Nat} {b q d : Bool} {r : Block}

theorem Released.again (h : Released x t b) (l : t≤s) (a : 4∣p)
    (u : Known (ray x s) r) (v : Known (ray x (s+p)) r) :
    Clock.Returns x (14+↑r.1) s p := by
  intro j z
  by_cases west : j≤14
  · rw [h.prior (by omega) _ west,h.prior l _ west,show (s+p)%4=s%4 by omega]
  have m : (j-15).toNat<r.1 := by omega
  have e := (v _ m).symm.trans (u _ m)
  rwa [show (15:Int)+↑(j-15).toNat=j by omega] at e

theorem Known.positions (h : Known (ray x s) (shaft b q d)) :
    ray x s (minor b)=q ∧ ray x s (major b)=d := by
  have a : ∀b q d, (inner b).1<(shaft b q d).1 ∧ (outer b q).1<(shaft b q d).1 ∧
      (shaft b q d).2.testBit (inner b).1=q ∧ (shaft b q d).2.testBit (outer b q).1=d := by
    decide +kernel
  obtain ⟨f,g,u,v⟩ := a b q d
  rw [h _ f,show (15:Int)+↑(inner b).1=minor b by cases b<;>rfl] at u
  rw [h _ g,show (15:Int)+↑(outer b q).1=major b by cases b<;>cases q<;>rfl] at v
  exact ⟨u,v⟩

theorem Fan.timing (h : Fan x t false b) (k : Nat) :
    let s := poll t k
    (Clock.Returns x (minor b-1) s 4 ∧ ray x (s+4) (minor b)=(!ray x s (minor b))) ∧
    (Clock.Returns x (major b-1) s 8 ∧ ray x (s+8) (major b)=(!ray x s (major b))) := by
  obtain ⟨q,d,e⟩ := h.motion k
  have f := h.main.turn k e
  have g := h.main.turn (k+1) f
  rw [show poll t (k+1)=poll t k+4 by unfold poll;omega] at f
  rw [show poll t (k+1+1)=poll t k+8 by unfold poll;omega,Bool.not_not,
    show West.carry b (!q) (West.carry b q d)=(!d) by cases b<;>cases q<;>cases d<;>decide] at g
  have i : ∀b q d,covers (shaft b q d) (inner b) := by decide +kernel
  have o : ∀b q d,covers (shaft b q d) (outer b q) := by decide +kernel
  have l : t≤poll t k := by unfold poll;omega
  have small := h.main.again l (by decide) (e.narrow (i ..)) (f.narrow (i ..))
  have large := h.main.again l (by decide) (e.narrow (o ..)) (g.narrow (o ..))
  rw [show (14:Int)+↑(inner b).1=minor b-1 by cases b<;>rfl] at small
  rw [show (14:Int)+↑(outer b q).1=major b-1 by cases b<;>cases q<;>rfl] at large
  exact ⟨⟨small,f.positions.1.trans (congrArg (!·) e.positions.1.symm)⟩,
    ⟨large,g.positions.2.trans (congrArg (!·) e.positions.2.symm)⟩⟩

theorem Digit.locate (u : Digit x p) {j : Int} (l : u.tick≤s)
    (e : Clock.Returns x (j-1) s p ∧ ray x (s+p) j=(!ray x s j)) : u.site=j := by
  have a := u.outside e.1
  apply Int.le_antisymm _ (by omega)
  apply Int.le_of_not_gt
  intro g
  have v := (u.prior.later l) j (by omega)
  rw [e.2] at v
  simp at v

theorem Fan.locate (h : Fan x t false b) :
    (h.digit 0).site=minor b ∧ (h.digit 1).site=major b := by
  let k := (h.digit 0).tick+(h.digit 1).tick
  exact ⟨(h.digit 0).locate (s:=poll t k) (by unfold poll k;omega) (h.timing k).1,
    (h.digit 1).locate (s:=poll t k) (by unfold poll k;omega) (h.timing k).2⟩

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West
