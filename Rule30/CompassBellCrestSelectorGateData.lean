import Rule30.CompassBellCrestSelectorGateResult
import Rule30.HiddenTileDifferencePacket

namespace Rule30.HiddenTile.Difference.Gate
open Balance (position block launch)

theorem packet (a b : Bool) (k : Nat) (u v : List Bool) (s : Bool) :
    Strip ((code a b k).row (u++s::v))
      (position k (u++s::v).length (u.length+1)) 8280 (block s) := by
  rw [encoded]
  intro i hi
  rw [board,if_neg (by
    unfold gate stop position launch Balance.port Balance.time
    rw [List.length_append,List.length_cons];omega),←Difference.encoded]
  exact Difference.packet k u v s _ hi

theorem outside (a b : Bool) (k : Nat) (u v : List Bool) (s : Bool) (i : Int)
    (e : ¬(position k (u++s::v).length (u.length+1)≤i ∧
        i<position k (u++s::v).length (u.length+1)+8280)) :
    (code a b k).row (u++s::v) i=(code a b k).row (u++false::v) i := by
  rw [encoded,encoded,board,board,
    show (u++false::v).length=(u++s::v).length by simp]
  split
  · rfl
  rw [←Difference.encoded,←Difference.encoded]
  have h := Difference.replace k u v s i
  dsimp only at h
  rw [if_neg e] at h
  exact h

theorem apart (a b c d : Bool) (k : Nat) (w : List Bool) (i : Int)
    (h : gate k w.length≤i) :
    (code a b k).row w i=(code c d k).row w i := by
  rw [encoded,encoded,board,board,if_neg (by omega),if_neg (by omega)]

theorem earlier (a b : Bool) (k : Nat) (w : List Bool) (h : k≤w.count true)
    (t : Nat) (p : t<stop k w.length) :
    ¬detector.fires (run ((code a b k).row w) t) := by
  rw [encoded]
  exact before (upper _ _ _ _) h p

theorem first (a b : Bool) (k : Nat) (w : List Bool) (h : k≤w.count true) :
    detector.eventually ((code (!a) b k).row w) ≠
      detector.eventually ((code a b k).row w) ↔ w.count true=k := by
  have p : ¬w.count true<k := by omega
  by_cases e : w.count true=k
  · simp [alarm,p,answer,choose,e]
  simp [alarm,p,answer,choose,e,show k<w.count true by omega]

theorem second (a b : Bool) (k : Nat) (w : List Bool) (h : k≤w.count true) :
    detector.eventually ((code a (!b) k).row w) ≠
      detector.eventually ((code a b k).row w) ↔ k<w.count true := by
  have p : ¬w.count true<k := by omega
  by_cases e : k<w.count true <;> simp [alarm,p,answer,choose,e]

end Rule30.HiddenTile.Difference.Gate
