import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainChargedWallView

/-! Both unbounded searches along a slot and the bounded search through its opcode agree through and including the first low. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Charged.Frontier
open Two.Residue Tag.Return.Needle
open Flow.Paths (Point tap)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

variable {M : Machine} {G i k z j n : Nat} {x : Row}

theorem zeroRay (h : Fits M G) (q : Int) :
    path M G (duration G*q)=q*widthRay G := by
  have v := atSlot h q (Int.le_refl 0) (ticks h)
  rwa [(corners h _).1,Int.zero_add,Int.add_zero] at v

theorem payRay (h : Fits M G) (q : Int) :
    path M G (turn M G q+duration G*q)=q*widthRay G+middleRay G := by
  have b := (bounds h q).2.2.2.2
  rw [atSlot h q b.1 b.2,(corners h q).2.1]

theorem outer (h : Fits M G) (i k z : Nat) :
    sample M G i (stamp G k z)=true ↔ z<factor G*i+G*k := by
  simp only [sample,stamp,decide_eq_true_eq]
  have v : (↑(45279*(G*k):Nat):Int)=path M G (duration G*↑k) := by
    rw [zeroRay h,Int.mul_comm (↑k : Int),widthRay,Int.mul_assoc]
    simp
  rw [v,compareTime h,phase,duration,Int.mul_assoc]
  rw [show (↑G: Int)*↑k=↑(G*k:Nat) from rfl]
  omega

theorem middle (h : Fits M G) (i k z : Nat) :
    sample M G i (entry G k z)=true ↔
      z<factor G*i+(G*k+(record M (k%(2*M.d))+1)) := by
  simp only [sample,entry,stamp,slab,Flow.Paths.join,decide_eq_true_eq]
  have v : (↑(45279*(G*k)+23483*G:Nat):Int)=
      path M G (turn M G ↑k+duration G*↑k) := by
    rw [payRay h,Int.mul_comm (↑k : Int),widthRay,middleRay,Int.mul_assoc]
    simp
  rw [v,compareTime h,phase,duration,turn,slotNat,Int.mul_assoc 30855]
  rw [show (↑G: Int)*↑k=↑(G*k:Nat) from rfl]
  omega

theorem indexMatches (h : Fits M G) (f : Live x M G i) (l : k≤i) :
    sample M G i (test G k)=tap x (test G k) := by
  rw [test]
  have v := Nat.mul_le_mul_left (factor G) l
  rw [startCell h f _ _ (by rw [rate];omega)]
  apply Bool.eq_iff_iff.mpr
  rw [outer h,bne_iff_ne,rate]
  omega

theorem commandMatches (h : Fits M G) (f : Live x M G i) (l : j≤opcode M i+1) :
    sample M G i (code G i j)=tap x (code G i j) := by
  rw [code]
  rw [centerCell h f _ _ (by rw [(paired M i).1,rate];omega)]
  apply Bool.eq_iff_iff.mpr
  rw [middle h,bne_iff_ne,(paired M i).1,rate]
  omega

theorem resultMatches (h : Fits M G) (f : Live x M G i) (l : n≤M.next i) :
    let p := output G M.d (line M i).a (i%M.d) i n
    sample M G i p=tap x p := by
  have := Nat.mul_le_mul_left M.d l
  dsimp only [output]
  rw [centerCell h f _ _ (by rw [debit h];omega)]
  apply Bool.eq_iff_iff.mpr
  rw [middle h,bne_iff_ne,debit h]
  omega

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Charged.Frontier
