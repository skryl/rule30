import Rule30.MiniWitness
import Rule30.MiniRun

/-!
The explicit stock moves 40 places to the right in its data indexing
every 28 ticks in the right-moving frame. The same return holds on the
unread half of a finite preparation of that stock.
-/
namespace Rule30.Diagonal.Packets.Mini
open Ground (right EqualTo)
open Packet Plan.Packed

def stock : Row := fun i => tile.testBit ((i+48705)%11510).toNat

def setup : Row := fun i =>
  if i≤ -25686 then stock i else patch.testBit (i+25685).toNat

theorem agrees : EqualTo setup stock (-25686) := fun _ hi => if_pos hi

theorem periodic (t : Nat) (i j : Int) (h : (i-j)%11510=0) :
    right stock t i = right stock t j := by
  apply Spatial.cone
  intro l _
  rw [stock,stock,show (i+l+48705)%11510=(j+l+48705)%11510 by omega]

theorem shifted {i j : Int} (h : (i-j)%11510=0) : stock i=stock j := by
  simpa [right,run] using periodic 0 i j h

private theorem packed :
    Has setup (-48705) 48718 total := by
  have a : Has setup (-48705) 11510 tile := by
    intro i hi
    rw [agrees _ (by omega),stock,show ((-48705+(i:Int)+48705)%11510).toNat=i by omega]
  have b : Has setup (-48705+↑(11510:Nat)) 11510 tile := by
    intro i hi
    rw [agrees _ (by omega),stock,
        show ((-48705+↑(11510:Nat)+(i:Int)+48705)%11510).toNat=i by omega]
  have c : Has setup (-48705+↑(11510+11510:Nat)) 25698 patch := by
    intro i _
    rw [setup,if_neg (by omega),
      show (-48705+↑(11510+11510:Nat)+(i:Int)+25685).toNat=i by omega]
  exact (a.append b).append c

theorem setup_head : Has setup (-43) 56 headBits := by
  have h : Has setup (-43) 56 (patch >>> 25642) := by
    intro i _
    rw [setup,if_neg (by omega),Nat.testBit_shiftRight,
      show (-43+(i:Int)+25685).toNat=25642+i by omega]
  exact h.replace (Nat.le_refl _) prefix_check

theorem setup_blank (i : Int) (hi : 2≤i) : setup i = false := by
  by_cases lt : i=2
  · subst i
    have a := setup_head 45 (by decide)
    exact a.symm.trans (by decide)
  have e := congrArg (fun x : Nat => x.testBit (i-3).toNat) high_check
  dsimp only at e
  rw [Nat.testBit_shiftRight,Nat.zero_testBit] at e
  rw [setup,if_neg (by omega),show (i+25685).toNat=25688+(i-3).toNat by omega]
  exact e

theorem stock_packed : Has stock (-48705) 11510 tile := by
  intro i hi
  rw [stock,show ((-48705+(i:Int)+48705)%11510).toNat=i by omega]

private theorem inside (i : Int) (lo : -48705≤i) (hi : i≤ -44) :
    right setup 28 i = setup (i+40) := by
  let j := (i+48705).toNat
  have e := ((packed.after 28 (m:=48662) (by decide)).replace (Nat.le_refl _) return_check)
    j (by unfold j;omega)
  rw [Nat.testBit_shiftRight,packed _ (by unfold j;omega),
      show -48705+↑(40+j:Nat)=i+40 by unfold j;omega,
      show -48705+↑(28:Nat)+j=i+↑(28:Nat) by unfold j;omega] at e
  exact e.symm

private theorem on_stock (i : Int) (hi : i≤ -25742) :
    right setup 28 i = right stock 28 i := by
  apply Spatial.cone
  intro l hl
  exact agrees _ (by omega)

theorem cycle (i : Int) : right stock 28 i = stock (i+40) := by
  let j := -48705+(i+48705)%11510
  have r : (i-j)%11510=0 := by unfold j;omega
  have lo : -48705≤j := by unfold j;omega
  have hi : j≤ -37196 := by unfold j;omega
  rw [periodic _ _ _ r,← on_stock _ (by omega),inside _ lo (by omega),agrees _ (by omega)]
  exact shifted (by omega)

theorem setup_return (i : Int) (hi : i≤ -44) :
    right setup 28 i = setup (i+40) := by
  by_cases lo : -48705≤i
  · exact inside _ lo hi
  rw [on_stock _ (by omega),cycle,agrees _ (by omega)]

end Rule30.Diagonal.Packets.Mini
