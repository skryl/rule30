import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatWestLocate

/-!
Signed four-state motion at the same two physical rays whichever
branch was computed. One decision increments forever, the other
decrements forever. No selection of a readout address is needed.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West
open Carrier (ray)
set_option maxRecDepth 6500
set_option maxHeartbeats 3100000

def slow (x : Row) (s : Nat) := ray x s 178
def fast (x : Row) (s : Nat) := ray x s 51
def value (x : Row) (s : Nat) := (fast x s).toNat+2*(slow x s).toNat
def visit (t k : Nat) := poll t k+96

theorem path : ∀b q d,
    let z := grow (shaft b q d) 96
    163<z.1 ∧ z.2.testBit 36=q ∧ z.2.testBit 163=(b == d) := by decide +kernel

variable {x : Row} {t k s : Nat} {b q d : Bool}

theorem Gauge.line (g : Gauge x s) (a : Known (ray x s) (shaft b q d)) :
    fast x (s+96)=q ∧ slow x (s+96)=(b == d) := by
  have e := g.run a 96
  obtain ⟨l,u,v⟩ := path b q d
  exact ⟨(e 36 (by omega)).symm.trans u,(e 163 l).symm.trans v⟩

theorem Fan.atPoll (h : Fan x t false b) (k : Nat) : Gauge x (poll t k) := by
  rw [show poll t k=t+(268+4*k) by unfold poll;omega]
  exact h.main.gauge (by omega)

theorem Fan.signed (h : Fan x t false b) (k : Nat) :
    let s := visit t k
    let r := visit t (k+1)
    fast x r=(!fast x s) ∧ slow x r=(slow x s ^^ (fast x s == b)) ∧
    value x r=(value x s+(if b then 1 else 3))%4 := by
  obtain ⟨q,d,p⟩ := h.motion k
  have e := (h.atPoll k).line p
  have f := (h.atPoll (k+1)).line (h.main.turn k p)
  dsimp only [value,visit]
  rw [f.1,f.2,e.1,e.2]
  cases b <;> cases q <;> cases d <;> decide

theorem Fan.current (h : Fan x t false b) (k : Nat) :
    value x (visit t k)=(value x (visit t 0)+(if b then 1 else 3)*k)%4 := by
  induction k with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero,value]
    cases fast x (visit t 0) <;> cases slow x (visit t 0) <;> decide
  | succ k ih =>
    rw [(h.signed k).2.2,ih]
    cases b <;> simp only [Bool.false_eq_true,if_false,if_true] <;> omega

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West
