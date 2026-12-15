import Rule30.CompassGrowthCounterRaceCascade

/-!
A lower-side repair through a known history. Only the isolated
reference x and the requested next lower state v enter the repair.
The actual upper input remains unrestricted.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade
open Quick.Seven.Library.Steer.Back (repair restore)
open Queue.Flare (lit)

def splice (x : Row) (d : Nat) (v : Row) : Row := fun j =>
  if j≤ -40 then v j else run x d j

def load (x : Row) (d : Nat) (v : Row) := repair x d (-40) (splice x d v)

theorem pull (x : Row) (d : Nat) (v : Row) :
    run (load x d v) d=splice x d v ∧
      ∀ k≤d,∀ j> (-40:Int)-↑d+↑k,run (load x d v) k j=run x k j := by
  apply restore
  intro j h
  rw [splice,if_neg (by omega)]

variable {x v old z : Row} {d k : Nat}

theorem change (a : Low old x) (b : Low z (load x d v)) (g : ∀ j≥6,z j=old j)
    {j : Int} (l : -40-↑d+↑k<j) : run z k j=run old k j := by
  apply light_cone
  intro i u _
  by_cases h : i<6
  · have q := (pull x d v).2 0 (Nat.zero_le _) i (by omega)
    rw [run,run] at q
    rw [a i h,b i h,q]
  exact g _ (by omega)

structure Mount (x v old z : Row) (d : Nat) : Prop where
  low : Low z (load x d v)
  high : ∀ j≥6,z j=old j
  agree : ∀ k≤d,Low (run old k) (run x k)

theorem Mount.above (a : Mount x v old z d) {j : Int} (l : -40-↑d+↑k<j) :
    run z k j=run old k j :=
  change (a.agree 0 (Nat.zero_le _)) a.low a.high l

theorem Mount.below (a : Mount x v old z d) (h : k≤d) :
    Low (run z k) (run (load x d v) k) := by
  intro j l
  induction k generalizing j with
  | zero => exact a.low j l
  | succ k ih =>
    by_cases e : -40-↑d+↑(k+1:Nat)<j
    · rw [a.above e,(pull _ _ _).2 _ h _ e,a.agree _ h _ l]
    rw [run,run,step,step,ih (by omega) _ (by omega),ih (by omega) _ l,ih (by omega) _ (by omega)]

theorem Mount.dark (a : Mount x v old z d) (h : k≤d+37) :
    lit (run z k) ↔ lit (run old k) := by
  rw [lit,lit,a.above (by omega),a.above (by omega),a.above (by omega),a.above (by omega)]

theorem Mount.sameStamp (a : Mount x v old z d) (h : k≤d) (t : Nat) :
    Stamp t (run z k) ↔ Stamp t (run old k) := by
  rw [Stamp,Stamp,Center.words_equal (x:=run z k) (y:=run old k) (b:=6)
      (fun i _ => a.above (by omega))]

theorem Mount.endLow (a : Mount x v old z d) (g : ∀ j, -40<j → j<6 → v j=run x d j) :
    Low (run z d) v := by
  intro j h
  rw [a.below (Nat.le_refl d) _ h,(pull _ _ _).1,splice]
  split
  · rfl
  exact (g j (by omega) h).symm

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade
