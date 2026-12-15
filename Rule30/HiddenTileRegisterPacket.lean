import Rule30.HiddenTileRegisterCode

/-! A sharp spatial separation. Everything west of the cut is
independent of the population word at fixed length. Everything
east of it is independent of the control bits. Changing one
population bit substitutes a literal 8280-bit packet. -/
namespace Rule30.HiddenTile.Register
open Restart (Bits)
open Curtain (top size port slot dock)
open Balance (block)

theorem abovePatch (m : Bits → Nat) (endAt : Bits → Int) (y : Bits → Row)
    (w : Bits) (i : Int) (l : endAt w≤i) (z : 0≤endAt w) :
    (Restart.install m endAt y).row w i=Station.code.right.read (i-endAt w).toNat := by
  rw [Encoding.row]
  simp only [Restart.install,List.length_ofFn]
  unfold Restart.base
  rw [if_neg (by omega)]
  dsimp only
  rw [dif_neg (by omega)]
  congr 1
  omega

theorem east (k : Nat) (w : Bits) (b c d : Bool) (i : Int)
    (l : top (size w.length)+23≤i) :
    row k w b c d i=Station.code.right.read (i-23-top (size w.length)).toNat := by
  rw [show i-23-top (size w.length)=i-(top (size w.length)+23) by omega]
  unfold row code
  apply abovePatch
  · exact l
  change 0≤top (size w.length)+23
  unfold top size
  omega

theorem separate (k : Nat) (w : Bits) (b c d : Bool) (i : Int) :
    row k w b c d i=if i<lip k w.length then lower w.length k b c d i
      else (Curtain.first k []).row w (i-23) := by
  by_cases h : i<top (size w.length)+23
  · rw [prepared k w b c d i h,board]
    split
    · rfl
    rename_i hi
    have u := tally k w.length
    rw [Curtain.exposed k [] w (i-23) (by unfold top at *;omega),Curtain.plant,
      if_neg (by unfold lip at hi;unfold port;omega)]
  have z : 0≤top (size w.length) := by unfold top size;omega
  rw [if_neg (by unfold lip;omega),east _ _ _ _ _ _ (by omega),Curtain.east _ _ _ _ (by omega)]

theorem position (k : Nat) (u v : Bits) (b : Bool) :
    lip k (u++b::v).length≤slot (u++b::v).length u.length+23 := by
  have p := tally k (u++b::v).length
  unfold lip slot dock Curtain.entry top size Curtain.time at *
  simp only [List.length_append,List.length_cons] at *
  omega

theorem independent (k : Nat) (u v : Bits) (a b c d : Bool) (i : Int) :
    let j := slot (u++a::v).length u.length+23
    row k (u++a::v) b c d i=
      if j≤i ∧ i<j+8280 then (block a).testBit (i-j).toNat
      else row k (u++false::v) b c d i := by
  dsimp only
  have e : (u++false::v).length=(u++a::v).length := by simp
  have p := position k u v a
  rw [separate,separate,e]
  by_cases l : i<lip k (u++a::v).length
  · rw [if_pos l,if_pos l,if_neg (by omega)]
  rw [if_neg l,if_neg l,Curtain.independent k [] u v a]
  rw [show i-23-slot (u++a::v).length u.length=i-(slot (u++a::v).length u.length+23) by omega]
  split <;> split <;> first | rfl | omega

end Rule30.HiddenTile.Register
