import Rule30.MovingReelTrack

/-!
The entire reader uses sites −12 through 10. Its periodic projection
is proved by the moving bit's stationary eleven-site invariant.
-/
namespace Rule30.MovingReel.Track
open Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race
open Rotor.Front.Pair.Compass.Queue.Flare (bit same)
open Cancel.Feedback (wall target)
open Center.Reverse (word)

def top (k : Nat) := ([42,43,41,46,35,52,23,49,26,42,42] : List Nat)[k]!
def model (b : Bool) (k : Nat) : Row := fun j =>
  if b && decide (6≤j) then (top k).testBit (j-6).toNat else bit (246+39*↑k+j)

theorem lows (k : Fin 11) :
    ∀w∈Spark.belt k.val,∀i : Fin 6,w.testBit i.val=(top k.val).testBit i.val := by
  decide +revert +kernel

theorem upper (n : Nat) {j : Int} (a : 6≤j) (l : j≤11) :
    run (target true) n j=(top (n%11)).testBit (j-6).toNat := by
  have e := lows ⟨n%11,by omega⟩ _ (Spark.beltRun n) ⟨(j-6).toNat,by omega⟩
  dsimp only at e
  rw [Center.word_bit _ _ (by omega),show (6:Int)+↑(j-6).toNat=j by omega] at e
  exact e

theorem empty (n : Nat) (j : Int) : run wall n j=bit (246+39*↑(n%11:Nat)+j) := by
  rw [←wallAt 0,←run_add,periodic]
  apply same
  rw [(Spark.dates _).2,(Spark.dates _).1];omega

theorem profile (n : Nat) (b : Bool) (j : Int) (l : j≤11) :
    run (reference b) n j=model b (n%11) j := by
  cases b
  · exact empty n j
  rw [reference,if_pos rfl,model]
  by_cases a : 6≤j
  · rw [if_pos (by simp [a])]
    exact upper _ a l
  rw [if_neg (by simp [a])]
  have f : Cancel.Held (target true) 6 := ⟨Cancel.Feedback.wall_base _,by decide +kernel⟩
  rw [(Cancel.Feedback.heldAfter f (by decide) n).1 _ (by omega)]
  apply same
  unfold Cancel.color
  omega

def ports (b : Bool) (k : Nat) := view (model b ((2+k)%11))

theorem snapshot (b : Bool) (t : Nat) : view (run (start b) t)=ports b (t%11) := by
  rw [start,←run_add,ports,show (2+t%11)%11=(2+t)%11 by omega]
  exact nearby fun j _ l=>profile _ _ _ (by omega)

theorem outset (b : Bool) : view (start b)=(true,initial b) := by
  rw [show start b=run (start b) 0 from rfl,snapshot]
  cases b <;> decide +kernel

theorem repeats (b : Bool) (t k : Nat) :
    view (run (start b) (t+11*k))=view (run (start b) t) := by
  rw [snapshot,snapshot,show (t+11*k)%11=t%11 by omega]

end Rule30.MovingReel.Track
