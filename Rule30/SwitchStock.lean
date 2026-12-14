import Rule30.SwitchOrbit

/-!
A 76-cell spatial period supplies a neutral record indefinitely.
The witness has a 79-site transient. The equality on an entire
half-line follows from the return at tick 16 and left permutivity.
-/
namespace Rule30.Switch
open Diagonal.Packets
open Ground (right)
open Packet Plan.Packed

def idle : Card := ⟨true,false,false,false,true⟩

theorem idle_act (x : Bool) : act idle x=x := by cases x <;> decide

def neutral : Program := fun _ => idle

def tile := 0x36c09f5d261e145fb23

def patch := 0x3f7f859fdcef02f6d56e36c09f5d261e145fb23

def stock (i : Int) := tile.testBit ((i+155)%76).toNat

def witness (i : Int) := if i< -155 then stock i else patch.testBit (i+155).toNat

theorem packed_stock : Has stock (-155) 76 tile := by
  intro i hi
  rw [stock,show ((-155+(i:Int)+155)%76).toNat=i by omega]

theorem packed_patch : Has witness (-155) 163 patch := by
  intro i hi
  rw [witness,if_neg (by omega),show (-155+(i:Int)+155).toNat=i by omega]

theorem matching (i : Int) (hi : i≤ -80) : witness i=stock i := by
  rw [witness]
  split
  · rfl
  rename_i h
  have z : agree 76 patch tile=true := by decide +kernel
  have a := packed_patch.replace (by decide) z
  have f := (a (i+155).toNat (by omega)).symm.trans
    (packed_stock (i+155).toNat (by omega))
  rw [show (-155:Int)+↑(i+155).toNat=i by omega] at f
  rw [witness,if_neg h] at f;exact f

theorem packed_pair : Has stock (-155) 152 (join 1 76 tile tile) := by
  apply packed_stock.append (m:=76)
  intro i hi
  rw [stock,show ((-155+↑(76:Nat)+(i:Int)+155)%76).toNat=i by omega]

theorem shifted {i j : Int} (h : (i+155)%76=(j+155)%76) : stock i=stock j := by
  rw [stock,stock,h]

theorem rotation (i : Int) : right stock 1 i=stock (i+49) := by
  let j := ((i+155)%76).toNat
  have k : agree 76 (evolve (join 1 76 tile tile) 1)
      ((join 1 76 tile tile) >>> 49)=true := by decide +kernel
  have e := convert packed_pair (by decide) k j (by unfold j;omega)
  rw [Nat.testBit_shiftRight,packed_pair _ (by unfold j;omega)] at e
  have a : right stock 1 i = right stock 1 (-155+j) :=
    Spatial.cone (fun _ _ => shifted (by unfold j;omega))
  exact a.trans (e.symm.trans (shifted (by unfold j;omega)))

theorem rotated (t : Nat) (i : Int) : right stock t i=stock (i+49*t) := by
  induction t generalizing i with
  | zero => simp [right,run]
  | succ t ih =>
    have e := rotation (i+49*t)
    rw [Ground.step] at e
    simp only [right,run,Int.natCast_zero,Int.add_zero] at e
    rw [Ground.step,ih,ih,ih,show i+1+49*t=i+49*t+1 by omega,
        show i+2+49*t=i+49*t+2 by omega,e]
    congr 1;omega

theorem returns (i : Int) (hi : i< -24) : right witness 16 i=witness (i+24) := by
  by_cases lo : -155≤i
  · have k : agree 131 (evolve patch 16) (patch >>> 24)=true := by decide +kernel
    have e := convert packed_patch (by decide) k (i+155).toNat (by omega)
    rw [Nat.testBit_shiftRight,packed_patch _ (by omega),
      show (-155:Int)+↑(24+(i+155).toNat:Nat)=i+24 by omega,
      show (-155:Int)+↑(i+155).toNat=i by omega] at e
    exact e.symm
  have a : right witness 16 i=right stock 16 i :=
    Spatial.cone (fun _ _ => matching _ (by omega))
  rw [a,rotated,matching _ (by omega)]
  exact shifted (by omega)

theorem witness_top (i : Int) (hi : 0≤i) : witness i=false := by
  rw [witness,if_neg (by omega)]
  apply Nat.testBit_lt_two_pow
  exact Nat.lt_of_lt_of_le (show patch<2^155 by decide +kernel)
    (Nat.pow_le_pow_right (by decide) (by omega))

theorem witness_writer : Has witness (-18) 18 (writer idle) := by
  have a : agree 18 (patch >>> 137) (writer idle)=true := by decide +kernel
  apply Has.replace (a:=patch >>> 137) _ (Nat.le_refl _) a
  intro i hi
  rw [Nat.testBit_shiftRight,packed_patch _ (by omega)]
  congr 1;omega

theorem witness_reader : Has (right witness 11) (-24) 6 (reader idle.e) := by
  have a : agree 6 (evolve (patch >>> 131) 11) (reader idle.e)=true := by decide +kernel
  apply convert (n:=28) _ (by decide) a
  intro i hi
  rw [Nat.testBit_shiftRight,packed_patch _ (by omega)]
  congr 1;omega

end Rule30.Switch
