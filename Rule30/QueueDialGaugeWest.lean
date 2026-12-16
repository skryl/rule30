import Rule30.QueueDialSwingResult

/-! All comparisons use one globally fixed period-143 strip west of the moving origin, even at the seam with the input patch. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Gauge
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
local notation "flow" => HiddenTile.Ivy.Fifo.line
open Flare (bit)
set_option maxRecDepth 3600
set_option maxHeartbeats 230000
set_option Elab.async false
open Gong (release)
open Cursor (seek)
local notation "meter" => Bearing.clock
local notation "unitClock" => Portico.unit
def rail : Row := fun i => Flare.bit (78+i)

theorem periodic (i : Int) : rail (i+143)=rail i := by
  unfold rail;apply Flare.same;omega

variable (p : CTS.Program) (w : Word)

theorem sentinel (i : Int) (l : i≤0) : Bearing.seed p w i=Flare.bit (38+i) := by
  rw [Bearing.seed]
  split
  · rfl
  rw [show i=0 by omega,(TrackOrigin.ready p w).1.1]
  decide

theorem fixed (i : Int) (l : i<0) : (unitClock p w).x i=rail i := by
  change frame (Bearing.seed p w) 1 i=_
  rw [frame,run,run,Rule30.step,Int.natCast_one,sentinel _ _ _ (by omega),sentinel _ _ _ (by omega)]
  by_cases g : i= -1
  · rw [g,localRule,show Flare.bit (38+(-1+1))=true by decide,Bool.true_or]
    decide
  rw [sentinel _ _ _ (by omega),show 38+(i+1-1)=38+(i+1)-1 by omega,
      show 38+(i+1+1)=38+(i+1)+1 by omega,Flare.tick,rail]
  congr 1;omega

theorem scaled (k : Nat) :
    (unitClock p w).row (2^(Bearing.level p w+k))=(meter p w).row (2^k) := by
  rw [Clock.row,Clock.row,show (unitClock p w).P=1 from rfl,Nat.one_mul,Nat.pow_add,
    show (meter p w).P=2^Bearing.level p w from Bearing.power p w]
  rfl

theorem negative (j : Nat) (l : Bearing.level p w≤j) : (unitClock p w).tap j<0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
  have a := (unitClock p w).change (Bearing.level p w+k)
  have b := (meter p w).change k
  rw [scaled] at a
  apply Int.lt_of_le_of_lt _ (Bearing.low p w k)
  exact Int.le_of_not_gt fun h => a.1 (b.2 _ h)

theorem localize (x : Row) (a : Int) (g : a<0)
    (h : seek (unitClock p w).d x (unitClock p w).x a) (i : Int) :
    seek (-1) x rail i ↔ i=a := by
  have l : seek (-1) x rail a := by
    refine ⟨by omega,by rw [←fixed p w _ g];exact h.2.1,?_⟩
    intro j u v
    rw [←fixed p w _ (by omega)]
    exact h.2.2 j u (by change j≤Portico.cap p w;unfold Portico.cap;omega)
  constructor
  · intro d
    rcases Int.lt_trichotomy i a with e|e|e
    · exact False.elim (l.2.1 (d.2.2 _ e l.1))
    · exact e
    exact False.elim (d.2.1 (l.2.2 _ e d.1))
  rintro rfl;exact l

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Gauge
