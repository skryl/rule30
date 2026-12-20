import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatTurnPulseLoop

/-!
Each generated write is used. Flipping it flips the corresponding
next raw input despite an intervening 12,286 or 12,287 ticks.
The statement uses the actual remaining row at the edit.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Pulse
open Ruler (frame)
open HiddenTile.Relay (put)
set_option maxHeartbeats 1250000
set_option maxRecDepth 4400

def alter (z : Row) (j : Int) := put z j (!z j)
def resume (z : Row) (k r : Nat) (j : Int) :=
  Rule30.run (alter (Rule30.run (poll z k) r) j) (12288-r)

theorem one (z : Row) (j i : Int) : alter z j i≠z i ↔ i=j := by
  by_cases l : i=j
  · subst i;simp [alter,put]
  simp [alter,put,l]

theorem transport (z : Row) (j : Int) (t : Nat) :
    Rule30.run (alter z j) t (j+↑t)=(!Rule30.run z t (j+↑t)) := by
  change frame (alter z j) t j=(!frame z t j)
  have q : Agree (alter z j) z (j+1) := by
    intro i l;rw [alter,put,if_neg (by omega)]
  induction t with
  | zero => rw [Ruler.origin,Ruler.origin,alter,put,if_pos rfl]
  | succ t ih =>
    rw [HiddenTile.advance,HiddenTile.advance,ih,q.front t _ (by omega),q.front t _ (by omega)]
    exact (by decide : ∀a b c : Bool,localRule (!a) b c=(!localRule a b c)) _ _ _

variable {z w : Row} {p x y v : Bool} {n k r : Nat}

theorem feed (z : Row) (k : Nat) (j : Int) (l : r≤12288) :
    resume z k r j (j+↑(12288-r:Nat))=(!poll z (k+1) (j+↑(12288-r:Nat))) := by
  rw [resume,transport,←run_add,Nat.add_sub_of_le l,poll,poll,←run_add,
    show time k+12288=time (k+1) by unfold time tick;omega]

theorem Running.use (h : Running z w n v p x y) (l : k<n) :
    let i := site k
    let j := site (k+1)
    resume z k 1 (i+3) (j+2)=(!Rule30.run (poll z k) 1 (i+3)) ∧
    resume z k 2 (i+2) j=(!Rule30.run (poll z k) 2 (i+2)) := by
  have a := feed z k (site k+3) (r:=1) (by decide)
  have b := feed z k (site k+2) (r:=2) (by decide)
  rw [show site k+3+↑(12288-1:Nat)=site (k+1)+2 by unfold site siteAt;omega] at a
  rw [show site k+2+↑(12288-2:Nat)=site (k+1) by unfold site siteAt;omega] at b
  obtain ⟨u,v,_⟩ := h.reread l
  rw [←u] at a
  rw [←v] at b
  exact ⟨a,b⟩

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Pulse
