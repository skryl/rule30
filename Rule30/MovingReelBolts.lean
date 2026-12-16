import Rule30.MovingReelFabric

/-! The fixed instruction 4190583 has a concrete common western
profile. Its finite prefix occupies exactly 2,430 sites. -/
namespace Rule30.MovingReel
open Packet Plan.Packed
open Routing.Op (LeftEq Pins readied recover)

def roll : Row := fun j =>
  if j< -2430 then weave 2430 j else if j<0 then apron.testBit (j+2430).toNat else false

theorem roll.present : (device false).Present roll := by
  have q : ∀ i : Fin 22,(device false).bits.testBit i.val=roll (-22+i.val) :=
    by decide +kernel
  intro i h
  exact q ⟨i,h⟩

def whole := join 1 28 (fabric >>> 9318) (join 1 2430 apron 0)

theorem roll.whole : Has roll (-2458) 2464 whole := by
  apply Has.append (n:=28) (m:=2436)
  · intro i h
    rw [Nat.testBit_shiftRight,roll,if_pos (by omega),weave,cloth]
    congr 1
    omega
  apply Has.append (n:=2430) (m:=6)
  · intro i h
    rw [roll,if_neg (by omega),if_pos (by omega)]
    congr 1
    omega
  intro i h
  rw [roll,if_neg (by omega),if_neg (by omega)]
  simp

private theorem hems : agree 2436 (evolve whole 14) (join 1 6 (fabric >>> 9340) apron)=true :=
  by decide +kernel

theorem roll.turn : LeftEq (onward roll) roll := by
  intro i l
  rw [onward]
  by_cases low : i< -2436
  · have q : run roll 14 (i-8)=run (weave 2430) 14 (i-8) := by
      apply light_cone
      intro j _ h
      exact if_pos (by omega)
    rw [q,show 14=2*7 by decide,weave.even,roll,if_pos (by omega),weave,cloth,cloth]
    congr 2
    omega
  have h : Has (run roll 14) (-2444) 2436 (join 1 6 (fabric >>> 9340) apron) :=
    (roll.whole.after (m:=2436) 14 (by decide)).replace (by decide) hems
  obtain ⟨a,b⟩ := Has.split (m:=2430) h
  by_cases small : i< -2430
  · have r := a (i+2436).toNat (by omega)
    rw [Nat.testBit_shiftRight,show (-2444:Int)+↑(i+2436).toNat=i-8 by omega] at r
    rw [←r,roll,if_pos small,weave,cloth]
    congr 1
    omega
  have r := b (i+2430).toNat (by omega)
  rw [show (-2444:Int)+↑(6:Nat)+↑(i+2430).toNat=i-8 by omega] at r
  rw [←r,roll,if_neg small,if_pos l]

def Steady (p : Modes) (n : Nat) := ∀ j, n≤j → select p j=false

variable {p : Modes} {n : Nat}

theorem Steady.loaded (h : Steady p n) : LeftEq (drive p n) roll := by
  have g (m k : Nat) (l : n≤k) : Pins (drive p k) (22*m) roll := by
    induction m generalizing k with
    | zero => intro i u v;omega
    | succ m ih =>
      have r := drive.load p k
      rw [h k l] at r
      have a := readied (device.safe false) r
      rw [show 22*(m+1)=22+22*m by omega]
      apply recover (device.safe false) a.1 roll.present (n:=22*m)
      rw [device.turn,device.turn]
      intro i lo hi
      have y := a.2 i hi
      rw [device.turn] at y
      rw [y,roll.turn i hi,ih (k+1) (by omega) i lo hi]
  intro i l
  exact g (-i).toNat n (by omega) i (by omega) l

theorem plain.steady : Steady plain 0 := fun j _ => plain.low j

end Rule30.MovingReel
