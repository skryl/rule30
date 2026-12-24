import Rule30.Period20MemoryBank

/-! The pulse selected by the two initial count bits faces an entirely clean periodic tape after 24 ticks. Coordinates here start at the western edge of the pulse. -/
namespace Rule30.Period20.Memory
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1800000

namespace Bank
open Packet (Has trit)

def shift (x : Row) : Row := fun j => x (j-19)

theorem shiftFrame (x : Row) (u : Nat) : frame (shift x) u=shift (frame x u) := by
  induction u with
  | zero => rw [Ruler.origin,Ruler.origin]
  | succ u ih =>
    funext j
    rw [evolve,ih]
    unfold shift
    rw [evolve,show j+1-19=j-19+1 by omega,show j+2-19=j-19+2 by omega]

variable (z y : Bool)

theorem aligned (t : Nat) (j : Int) :
    frame (afterLaunch z y) t j=frame (input z y) (24+t) (j-19) := by
  rw [Ruler.add]
  exact congrFun (shiftFrame (frame (input z y) 24) t) j

theorem window :
    Block.atSite ⟨116,((start z y).after 24).bits⟩ (afterLaunch z y) (-100) := by
  intro i hi
  change i<116 at hi
  change frame (input z y) 24 (-100+↑i-19)=_
  rw [show -100+↑i-19=(-119:Int)+↑i by omega]
  exact Block.run (installed z y) 24 i (Nat.lt_of_lt_of_le hi (table z y).1)

theorem far (j : Int) (l : j< -100) : afterLaunch z y j=Ruler.background j := by
  have r : afterLaunch z y=frame (shift (input z y)) 24 := (shiftFrame _ 24).symm
  have q : frame (shift (input z y)) 24 j=frame Ruler.background 24 j := by
    apply light_cone
    intro i a b
    rw [shift]
    by_cases u : i-19< -119
    · rw [(tails z y _).1 u,show i-19+19=i by omega]
    have v := prefixTable z ⟨(i+100).toNat,by omega⟩
    dsimp only at v
    rw [show ↑(i+100).toNat-100=i by omega] at v
    rw [input,literal,if_pos (by omega),westRow,if_neg u,if_neg (by omega),
      show i-19+119=i+100 by omega,v]
  rw [r,q,show (24:Nat)=12*2 by decide,Ruler.steady]

theorem clean (j : Int) (a : j<0) : afterLaunch z y j=Ruler.background j := by
  by_cases u : j< -100
  · exact far z y j u
  have h := Block.read (window z y) (a:=0) (w:=100) (by decide : 0+100≤116)
  dsimp only [Nat.shiftRight_zero] at h
  rw [(table z y).2.1] at h
  have e := (h (j+100).toNat (show (j+100).toNat<100 by omega)).trans
    (padTable ⟨(j+100).toNat,by omega⟩)
  dsimp only at e
  rwa [show -100+↑(0:Nat)+↑(j+100).toNat=j by omega,
    show ↑(j+100).toNat-100=j by omega] at e

theorem tape : Weighted.Tape (afterLaunch z y) 0 [] := by
  intro n i l
  rw [clean _ _ _ (by omega),Ruler.background]
  congr 1
  omega

theorem ready :
    Weighted.Ready (afterLaunch z y) 0 (Ruler.pulse (flag z y)) [] := by
  refine ⟨tape z y,?_⟩
  have e := Block.read (window z y) (a:=100) (w:=16) (by decide : 100+16≤116)
  dsimp only at e
  rw [(table z y).2.2] at e
  exact fun i hi => (e i hi).symm

end Bank

end Rule30.Period20.Memory
