import Rule30.CompassGrowthCounterRaceReboundWatch

/-!
Each checkpoint relates the actual physical row, the reader
position and an ordinary two-counter configuration. The wave
invariant is local to the current pass, so an edited front
may enter directly on a debit rather than at input time.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Rebound
open Stop (detector)
open Cancel.Feedback (visit)

inductive At : State → Int → Row → Prop
  | start (x y : Nat) : At (root x y) 0 (seed x y)
  | drain {n i y : Nat} (a : i≤n) :
      At (drain n i y) 0 (run (seed (n+1) y) (visit 0 i))
  | grow {x y : Nat} {z : Row} (g : ¬detector.eventually z) : At (grow x y) 0 z
  | beginY {m : Nat} {z : Row} (a : Front m 25 z) : At (beginY m) 0 z
  | debit {m i : Nat} {z : Row} (h : 0<i) (b : i≤m) (a : Front m (scan i) z) :
      At (debit m i) (out i) z
  | credit {m i : Nat} {z : Row} (h : digit i=2) (b : i<m) (a : Front m (scan i) z) :
      At (credit m i) (out i+1) (step z)
  | back {m i : Nat} {z : Row} (h : 0<m) (b : i≤m/3) (a : Front m (home m i) z) :
      At (back m i) (west m i) z
  | refill {m i : Nat} {z : Row} (b : i<m/3) (a : Front m (home m i+1) z) :
      At (refill m i) (west m i-1) z
  | stop {y : Nat} {j : Int} {z : Row} (g : detector.eventually z) : At (halt y) j z

def Advances (c : State) (j : Int) (z : Row) : Prop :=
  ∃ (k : Nat) (j' : Int), Follows c.pc j z (single c).pc j' k ∧
    At (single c) j' (run z k) ∧ ∀n<k,¬detector.fires (run z n)

variable {m t k : Nat} {z : Row}

theorem Front.safe (a : Front m t z) (h : t+k≤limit m) : ∀n<k,¬detector.fires (run z n) :=
  fun n l => (a.after n).silent (by omega)

theorem Front.carry (a : Front m t z) {u : Nat} (h : t+k=u) : Front m u (run z k) :=
  h ▸ a.after k

theorem At.finish {c : State} {j : Int} (a : At c j z) (l : done c) :
    detector.eventually z := by
  rw [live] at l
  cases a with
  | stop g => exact g
  | _ => cases l

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Rebound
