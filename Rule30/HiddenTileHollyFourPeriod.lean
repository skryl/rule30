import Rule30.HiddenTileHollyFourAlarm
import Rule30.HiddenTileBirchTail

/-! A fixed choice of selector and delay uses a single pair of
periodic exteriors over all sixteen possible stored words. -/
namespace Rule30.HiddenTile.Holly.Home.Four
open Birch (Returns Exterior)
open Fir (view)

variable {x : Row} {n a d : Nat} {u v : Nibble}

theorem Ready.returns (g : Ready x n u v) : Returns x (duration n) period := by
  have h : Tally.Repeats quiet 0 1 := ⟨by decide,fun _ _ => rfl⟩
  have a := g.result.after 1
  rw [still,orbit,Nat.mul_one] at a
  have b : Tally.Ready (run (run x (duration n)) period) quiet 0 (answer u v) := by
    rw [Tally.Ready,←h.same];exact a
  intro j l
  rw [run_add]
  by_cases r : j<0
  · exact (b.base j r).trans (g.result.base j r).symm
  have z : 0<width (entry (answer u v)) := (by decide : ∀i : Value,0<width (entry i)) _
  rw [show j=0 by omega]
  exact (b.word 0 z).symm.trans (g.result.word 0 z)

theorem sameWest (n : Nat) (u v : Nibble) (j : Int) (l : j<distance n) :
    initRow n u v j=initRow n 0 v j := by
  rw [initRow,initRow,loadAt,loadAt,if_pos (by omega),if_pos (by omega)]

theorem shared (n : Nat) (v : Nibble) :
    ∃a d,0<d ∧ Exterior (initRow n 0 v) a d ∧
      ∀u,Ready (initRow n u v) n u v ∧
      (∀j,j<distance n → initRow n u v j=initRow n 0 v j) ∧
      ∀j,distance n+30≤j → initRow n u v j=false := by
  obtain ⟨a,d,l,_,e⟩ := (startRow n 0 v).returns.exterior (by decide)
  refine ⟨a,d,l,e,fun u => ⟨startRow n u v,sameWest n u v,?_⟩⟩
  intro j m
  rw [initRow,loadAt,if_neg (by omega)]
  have a : shell (encode u)<2^30 := (by decide : ∀i : Nibble,shell i<2^30) _
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le a (Nat.pow_le_pow_right (by decide) (by omega)))

end Rule30.HiddenTile.Holly.Home.Four
