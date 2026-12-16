import Rule30.QueueDialSkateRay

/-! At least the nearer mismatch lies in the first four front widths. Truncation therefore preserves the order of the two probes. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Skate
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
local notation "flow" => HiddenTile.Ivy.Fifo.line
open Flare (bit)
set_option maxRecDepth 3600
set_option maxHeartbeats 230000
set_option Elab.async false
open Gong (release)
open Gauge (rail)
open Cursor (seek)
local notation "meter" => Bearing.clock
local notation "unitClock" => Portico.unit
def race (t : Nat) (x y : Row) (b : Bool) :=
  ∃i k,sampleAt x (2*t) i ∧ sampleAt y (2*t) k ∧ b=decide (k<i)

theorem race_order {x y : Row} {i k : Int} {t : Nat}
    (a : seek (-1) x rail i) (b : seek (-1) y rail k)
    (h : -2*↑t≤i ∨ -2*↑t≤k) (c : Bool) :
    race t x y c ↔ c=decide (i<k) := by
  have l := a.1
  have r := b.1
  have e : min (2*t) (distance k)<min (2*t) (distance i) ↔ i<k := by
    unfold distance;omega
  simp [race,score x i a,score y k b,e]

variable (p : CTS.Program) (w : Word)

theorem closer (j : Nat) (l : 12≤2^j) :
    -2*↑(2^j:Nat)≤(unitClock p w).tap j := by
  have x : Flare.Base (unitClock p w).x 0 78 := by
    intro i g;rw [Gauge.fixed _ _ _ g,Int.sub_zero];rfl
  obtain ⟨i,b,f⟩ := target x j l
  have v := (unitClock p w).change j
  rw [Clock.row,show (unitClock p w).P=1 from rfl,Nat.one_mul] at v
  exact Int.le_trans b (Int.le_of_not_gt fun h => f (v.2 i h))

theorem ready (g : w≠[]) : 3≤Bearing.level p w := by
  have f : 0<(data p).length := by
    rw [Queue.length]
    exact Nat.mul_pos (by unfold width;omega) p.positive
  have l := List.length_pos_iff.mpr g
  rw [Cursor.starts,Cursor.initial];omega

theorem nearby (j : Nat) (h : Bearing.level p w≤j+1) (g : w≠[]) :
    -2*↑(2^(j+1)*2:Nat)≤(unitClock p w).tap (j+2) := by
  have f := ready p w g
  have e : 12≤(2:Nat)^(j+2) :=
    Nat.le_trans (by decide : 12≤(2:Nat)^4) (Nat.pow_le_pow_right (by decide) (by omega))
  have v := closer p w (j+2) e
  rwa [Nat.pow_succ _ (j+1)] at v

theorem order (j : Nat) (h : Bearing.level p w≤j+1) (g : w≠[]) (b : Bool) (v : Word) (c : Bool) :
    let q := unitClock p w
    let a := release (j+1) (b::v)
    let u := 2^(j+1)
    race (u*2) (q.row (a+u*4)) (q.row (a+u*6)) c ↔ c=b := by
  intro q a u
  have f := Gauge.witness p w j h b v (q.tap (Cursor.atFour j b)) (q.tap (Cursor.atSix j b))
  have e := nearby p w j h g
  have k : q.tap (j+3)<q.tap (j+2) := q.decrease (j+2)
  rw [race_order (f.1.mpr rfl) (f.2.mpr rfl) (by
    cases b
    · exact .inl e
    exact .inr e)]
  cases b
  · exact by rw [decide_eq_false (show ¬(unitClock p w).tap (Cursor.atFour j false)<
        (unitClock p w).tap (Cursor.atSix j false) from Int.not_lt.mpr (Int.le_of_lt k))]
  change (c=decide (q.tap (j+3)<q.tap (j+2))) ↔ c=true
  rw [decide_eq_true k]

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Skate
