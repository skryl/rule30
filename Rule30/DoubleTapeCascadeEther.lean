import Rule30.DoubleTapeCascadeSize

/-! An infinite supply of zero digits on one fixed periodic left
background. The packed certificate consists of 14 boundary blocks,
a cycle of 254 blocks and one repeated block to check the wrap. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Direction.Cascade
open Ruler

def key : Nat :=
  0x13127e3218fca9475de57a2b0fe6f3b570685acd1d0a53e575673d241b78dba13d6ba7b3695bb027651567744bc5bb4afcf9391d6b83ca7eef5a3ce75a323ab374e9c3b2025412340ec5c1bcd1c00dc910df33b7a5578a7a14c6180f37ffb6afcd28b389edd5e5bfe6c246c4ea0de1f5a9d03a7d69c853339fba053cf408941a96f672c1e232915d1bccd18f3dcc28b254ae34b9ce318c252b300dbe55f671b7b6379785f7b23f12573ec8329f7c2c2641c2f7b5ba231dcde5a73de505eb96c78eff86214d054cfe9adb252ec0da023d891fe61565236744a798e96007fac250939d0dfb591f012ee0ae87a6d97cde8f33e3378e1d111cc76651a6cc904da87cf38edd450825b2b2452969ba4e938142d5434e75294e10b930df1158f3abe7f56465d8e7858a01699e1b08ce2eee20deece7df6452fa591e39b91359b47eb57c05e47453544618aff810decde625bd02c1275710573c8234978760706ee1381cf3d87dc2cb10dd6ad9f62fc625996919516577f222e4bf212a2e40345e9f269d7fb4939a1f8b8090878b60781d94ef54f473d084773b413d8a25d69eb130d70a1bd735dd261788d7bb9474ddd46d9de7338f090c61c2d5cb4215cbcb1bd62c590bc91548a792c0593d9e59241f332ed03d6a3569a1a54065ff67b6dd71d9e69bdf3aee3a3db7afccf4c2a41c8782852716e0844d030870a4d0c34998c828f607c01ca7c5358839f53f6759fc47cd46cb9b39cbe9fcd1bd241b78

def ether : Row := fun i =>
  key.testBit (if i< -4304 then ((i+4304)%4064).toNat else (i+4304).toNat)

def profile (j : Int) : Row := fun i => ether (i-j)

private theorem repeated (i : Fin 16) :
    key.testBit (4064+i.val)=key.testBit i.val := by decide +revert +kernel

theorem ether.periodic (i : Int) (lo : i< -224) :
    ether i=key.testBit ((i+4304)%4064).toNat := by
  unfold ether
  split
  · rfl
  by_cases low : i< -240
  · rw [Int.emod_eq_of_lt (by omega) (by omega)]
  have r := repeated ⟨(i+240).toNat,by omega⟩
  dsimp only at r
  rw [show (i+4304).toNat=4064+(i+240).toNat by omega,
    show ((i+4304)%4064).toNat=(i+240).toNat by omega]
  exact r

theorem profile.periodic (j i : Int) (hi : i<j-224) :
    profile j (i-4064)=profile j i := by
  rw [profile,profile,ether.periodic _ (by omega),ether.periodic _ (by omega),
    show (i-4064-j+4304)%4064=(i-j+4304)%4064 by omega]

theorem keyRead {x : Row} {b : Int} {w : Nat}
    (eq : ∀ i : Nat, i<w → x (b+i)=key.testBit i) (t i : Nat) (bound : i+2*t<w) :
    frame x t (b+i)=(evolve key t).testBit i := by
  let y : Row := fun j => key.testBit (j-b).toNat
  have p : Packed y b key := by
    intro a
    rw [show y (b+a)=key.testBit (b+↑a-b).toNat by rfl,show (b+↑a-b).toNat=a by omega]
  have e : frame x t (b+i)=frame y t (b+i) := by
    apply light_cone
    intro j lo hi
    have u := eq (j-b).toNat (by omega)
    rw [show b+↑(j-b).toNat=j by omega] at u
    exact u
  exact e.trans (p.after _ _)

private theorem rolled : evolve key 8 &&& mask 4288=key >>> 16 := by decide +kernel

theorem ether.advance (i : Int) (hi : i< -16) : frame ether 8 i=ether (i+16) := by
  let r := if i< -4304 then ((i+4304)%4064).toNat else (i+4304).toNat
  let b := i-↑r
  have small : r<4288 := by unfold r;split <;> omega
  have eq (k : Nat) (hk : k<r+17) : ether (b+k)=key.testBit k := by
    by_cases low : i< -4304
    · have er : r=((i+4304)%4064).toNat := if_pos low
      rw [ether.periodic _ (by unfold b;omega)]
      have wrapped : (b+4304)%4064=0 := by unfold b;omega
      by_cases left : k<4064
      · rw [show ((b+↑k+4304)%4064).toNat=k by omega]
      have u := repeated ⟨k-4064,by omega⟩
      dsimp only at u
      rw [show 4064+(k-4064)=k by omega] at u
      rw [show ((b+↑k+4304)%4064).toNat=k-4064 by omega]
      exact u.symm
    have eb : b= -4304 := by unfold b r;rw [if_neg low];omega
    rw [eb,ether,if_neg (by omega),show ((-4304:Int)+↑k+4304).toNat=k by omega]
  have a := keyRead eq 8 r (by omega)
  have z := eq (r+16) (by omega)
  rw [show b+↑r=i by unfold b;omega] at a
  rw [show b+↑(r+16:Nat)=i+16 by unfold b;omega] at z
  rw [a,z]
  have e := congrArg (fun w : Nat => w.testBit r) rolled
  dsimp only at e
  rw [Nat.testBit_and,show mask 4288=Rule30.Plan.Packed.ones 4288 by rfl,
    Rule30.Plan.Packed.ones_bit,decide_eq_true small,Bool.and_true,Nat.testBit_shiftRight,
    Nat.add_comm 16] at e
  exact e

theorem profile.advance (j i : Int) (hi : i<j-16) :
    frame (profile j) 8 i=profile (j-16) i := by
  have eq : profile j=shift ether (-j) := by funext k;rw [profile,shift,Int.sub_eq_add_neg]
  rw [eq,move,shift,ether.advance _ (by omega),profile,show i+ -j+16=i-(j-16) by omega]

theorem profile.word (j : Int) : Fits (profile j) (j-16) 16 (Cascade.word 0) := by
  have table (i : Fin 16) : key.testBit (4288+i.val)=(Cascade.word 0).testBit i.val := by
    decide +revert +kernel
  intro i hi
  rw [profile,ether,if_neg (by omega),show (j-16+↑i-j+4304).toNat=4288+i by omega]
  exact table ⟨i,hi⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Direction.Cascade
