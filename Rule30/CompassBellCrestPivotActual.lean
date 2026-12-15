import Rule30.CompassBellCrestPivotBalance

namespace Rule30.HiddenTile.Difference.Pivot
open Ruler (frame)

theorem above (a b c d : Bool) (k : Nat) (w : List Bool) (t : Nat) :
    ∀i≥gate k w.length,frame (board a b k w) t i=frame (board c d k w) t i := by
  induction t with
  | zero =>
    intro i h
    rw [Ruler.origin,Ruler.origin,board,board,if_neg (by omega),if_neg (by omega)]
  | succ t ih =>
    intro i h
    rw [advance,advance,ih _ h,ih _ (by omega),ih _ (by omega)]

theorem pair (a b l r : Bool) (k : Nat) (w : List Bool) (h : k≤w.count true) :
    run ((code (a ^^ l) (b ^^ r) k).row w) (stop k w.length)=
      change (run ((code a b k).row w) (stop k w.length)) l r false := by
  rw [encoded,encoded]
  have p := ready (upper (a ^^ l) (b ^^ r) k w) (lower _ _ _ _) h
  have q := changed (ready (upper a b k w) (lower _ _ _ _) h) l r false
  funext i
  by_cases west : i≤ -32
  · rw [p.1 i west,q.1 i west]
  by_cases near : i< -14
  · have z := (p.2 (i+64).toNat (by omega)).trans (q.2 (i+64).toNat (by omega)).symm
    rwa [show (-64:Int)+↑(i+64).toNat=i by omega] at z
  have z := above (a ^^ l) (b ^^ r) a b k w (stop k w.length)
    (i-↑(stop k w.length)) (by unfold gate;omega)
  rw [frame,frame,Int.sub_add_cancel] at z
  rw [change,if_neg (by omega),if_neg (by omega)]
  simp only [ite_self,Bool.xor_false]
  exact z

theorem entries (a b l r : Bool) (w : List Bool) :
    run ((balanced (a ^^ l) (b ^^ r)).row w) (date w)=
      change (run ((balanced a b).row w) (date w)) l r false := by
  rw [date,←(dimensions w w).1]
  exact pair _ _ _ _ _ _ (total w).1

theorem tests (a b l r f : Bool) (w : List Bool) :
    Outcome (change (run ((balanced a b).row w) (date w)) l r f) 0
      (answer (a ^^ l) (b ^^ r) (uneven w ^^ f)) (due (a ^^ l) (b ^^ r) (uneven w) f) := by
  rw [date,←(dimensions w w).1,←(total w).2]
  exact diagnostic _ _ _ _ (total w).1 l r f

theorem transfer (a b l r f : Bool) (w : List Bool) :
    detector.eventually (change (run ((balanced a b).row w) (date w)) l r f) ↔
      answer (a ^^ l) (b ^^ r) (uneven w ^^ f)=true :=
  outcome (tests _ _ _ _ _ _)

end Rule30.HiddenTile.Difference.Pivot
