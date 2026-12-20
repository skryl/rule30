import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatWestMotor

/-!
A clocked segment can begin at any nonnegative time. In particular
this applies after changing one actual site beyond the two clock rays.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West
open Carrier (ray)
open Packet (Has)
set_option maxRecDepth 5400
set_option maxHeartbeats 2600000

def Gauge (x : Row) (s : Nat) := ∀i, Has (ray x (s+i)) 13 2 (wireBit i)

def alter (x : Row) (s : Nat) (i : Int) (b : Bool) :=
  view (Guard.trial x s (i-↑s) b) (-(s:Int))

variable {x : Row} {t k s : Nat} {i : Int} {b q d : Bool} {p : Block}

theorem Released.gauge (h : Released x t b) (a : 4∣s) : Gauge x (t+s) := by
  intro j
  have c := h.clock (s+j)
  rw [←Nat.add_assoc,show wireBit (s+j)=wireBit j by
    unfold wireBit;rw [show (s+j)%4=j%4 by omega]] at c
  exact c

theorem Gauge.later (h : Gauge x s) (a : 4∣k) : Gauge x (s+k) := by
  intro j
  have c := h (k+j)
  rw [←Nat.add_assoc,show wireBit (k+j)=wireBit j by
    unfold wireBit;rw [show (k+j)%4=j%4 by omega]] at c
  exact c

theorem Gauge.run (h : Gauge x s) (a : Known (ray x s) p) (k : Nat) :
    Known (ray x (s+k)) (grow p k) := by
  induction k with
  | zero => exact a
  | succ k ih =>
    rw [←Nat.add_assoc,grow]
    exact rise (h k) ih

theorem location (x : Row) (s : Nat) (i : Int) (d : Bool) (t : Nat) (j : Int) :
    ray (alter x s i d) t j=Rule30.run (Guard.trial x s (i-↑s) d) t (j-↑(s+t:Nat)) := by
  rw [ray,alter,Guard.probe,Ruler.frame]
  congr 1;omega

theorem sites (x : Row) (s : Nat) (i : Int) (d : Bool) :
    ray (alter x s i d) 0 i=d ∧
    ∀j,j≠i → ray (alter x s i d) 0 j=ray x s j := by
  refine ⟨?_,?_⟩
  · rw [location,Nat.add_zero,Rule30.run]
    exact if_pos rfl
  intro j a
  rw [location,Nat.add_zero,Rule30.run]
  exact if_neg (by omega)

theorem Gauge.edited (h : Gauge x s) (l : 14<i) (v : Bool) :
    Gauge (alter x s i v) 0 := by
  have e : Carrier.Agree 14 (ray (alter x s i v) 0) (ray x s) :=
    fun j a=>(sites x s i v).2 j (by omega)
  intro j u r
  rw [Carrier.add,e.after j _ (by omega),←Carrier.add]
  exact h j u r

theorem Known.replaceEnd (h : Known (ray x s) p) (v : Bool) :
    Known (ray (alter x s (15+↑p.1) v) 0) (West.extend p v) := by
  let e := sites x s (15+↑p.1) v
  have a : Known (ray (alter x s (15+↑p.1) v) 0) p := by
    intro j r
    rw [e.2 _ (by omega)]
    exact h _ r
  have q := a.extend
  rwa [e.1] at q

theorem Gauge.turn (h : Gauge x s) (a : Known (ray x s) (shaft b q d)) :
    Known (ray x (s+4)) (shaft b (!q) (carry b q d)) :=
  (h.run a 4).narrow (rotate b q d)

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West
