import Rule30.CompassBellCrestSelectorNextPhysical

namespace Rule30.HiddenTile.Selector.Next

set_option maxHeartbeats 6000000 in
theorem separate : ∀a b c d,∀t : Fin 34,
    layer a b c d t.val >>> 2=layer a b false false t.val >>> 2 := by
  decide +kernel

theorem command (on a b c d e f : Bool) (w : List Bool) (i : Int)
    (h : i≠-19 ∧ i≠-18) : board on a b c d w i=board on a b e f w i := by
  rw [encoded,encoded,raw,raw]
  split
  · have v : phase w.length<34 := by unfold phase;omega
    have r := separate a b c d ⟨phase w.length,v⟩
    have q := separate a b e f ⟨phase w.length,v⟩
    have y := congrArg (fun a : Nat => a.testBit (i+17).toNat) (r.trans q.symm)
    simp only [Nat.testBit_shiftRight] at y
    rw [show (i+19).toNat=2+(i+17).toNat by omega]
    exact y
  rfl

theorem packet (a b c d : Bool) (u v : List Bool) (l : Bool) :
    Strip (board true a b c d (u++l::v)) (start v) 510 (block u.length l) := by
  intro i hi
  rw [encoded,raw,if_neg (by unfold start;omega)]
  exact Selector.packet a b u v l i hi

theorem outside (a b c d : Bool) (u v : List Bool) (p q : Bool) (i : Int)
    (e : ¬(start v≤i ∧ i<start v+510)) :
    board true a b c d (u++p::v) i=board true a b c d (u++q::v) i := by
  rw [encoded,encoded,raw,raw,show (u++p::v).length=(u++q::v).length by simp]
  split
  · rfl
  exact Selector.outside _ _ _ _ _ _ _ e

end Rule30.HiddenTile.Selector.Next
