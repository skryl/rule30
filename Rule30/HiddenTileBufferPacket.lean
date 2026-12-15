import Rule30.HiddenTileBufferRaw

/-! In the initial patch the first data packet and its enable bit
are supported on disjoint half-lines. After recovery the same
separation is available at every subsequent command. -/
namespace Rule30.HiddenTile.Buffer
open Restart (Bits)

def front (k : Nat) := origin (margin (k+1)) (k+1)

theorem top (commands : Bits → List Command) (w : Bits) (i : Int)
    (l : origin (margin (commands w).length) (commands w).length≤i) :
    let j := origin (margin (commands w).length) (commands w).length
    (code commands).row w i=if i<j+26 then (0x2ad4 : Nat).testBit (i-j).toNat
      else Station.code.right.read (i-(j+26)).toNat := by
  dsimp only
  split
  · rename_i h
    have g := Restart.installed
      (size:=fun w => amount (margin (commands w).length) (commands w).length)
      (endAt:=fun w => origin (margin (commands w).length) (commands w).length+26)
      (row:=fun w => board (commands w)) (w:=w) (outer (commands w)) i h
    change (code commands).row w i=board (commands w) i at g
    rw [board,if_neg (by omega)] at g
    exact g
  unfold code
  apply Register.abovePatch
  · omega
  unfold origin margin center
  omega

theorem rawReady (ds : Digits) (a b : Bool) :
    Ready (program.row (wire ((a,b)::ds))) (front ds.length) false
      (raw (a,b)) (chain (margin (ds.length+1)) (ds.map raw)) := by
  have z := initial (encode raw) (wire ((a,b)::ds))
  rw [encoded,List.map_cons,List.length_cons,List.length_map] at z
  have v := z.ready
  rw [List.length_cons,List.length_map] at v
  exact v

theorem cap (ds : Digits) (a b : Bool) (i : Int) (l : front ds.length≤i) :
    program.row (wire ((a,b)::ds)) i=
      if i<front ds.length+26 then (0x2ad4 : Nat).testBit (i-front ds.length).toNat
      else Station.code.right.read (i-(front ds.length+26)).toNat := by
  have z := top (encode raw) (wire ((a,b)::ds)) i
  rw [encoded,List.length_map,List.length_cons] at z
  exact z l

theorem independent (ds : Digits) (a b : Bool) (i : Int) :
    let j := front ds.length
    program.row (wire ((a,b)::ds)) i=
      if j-828≤i ∧ i<j then (block a).testBit (i-(j-828)).toNat
      else program.row (wire ((false,b)::ds)) i := by
  dsimp only
  by_cases h : i<front ds.length
  · simp only [and_iff_left h]
    exact replacement (rawReady ds a b) (rawReady ds false b) i h
  rw [if_neg (by omega),cap _ _ _ _ (by omega),cap _ _ _ _ (by omega)]

theorem enableOnly (ds : Digits) (a b : Bool) (i : Int) (l : front ds.length-906≤i) :
    program.row (wire ((a,b)::ds)) i=program.row (wire ((a,false)::ds)) i := by
  by_cases h : i<front ds.length
  · exact separate (rawReady ds a b) (rawReady ds a false) i l h
  rw [cap _ _ _ _ (by omega),cap _ _ _ _ (by omega)]

end Rule30.HiddenTile.Buffer
