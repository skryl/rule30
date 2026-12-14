import Rule30.CompassFourPages

/-!
A literal nine-bit marker appears exactly once on the entire
two-sided trajectory. This checks all earlier and later ticks,
including those between controller returns.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Four.Signed
open Ruler
open Counter (key)

private def prior := 0x1041231c433a97

private theorem previous : Holds (page (-1)) 1 0 prior := by
  have e : Ready (page (-1)) key ⟨false,true,true,true⟩ := by
    have h := page.ready (-1)
    rw [show orbit key start ((-1:Int)%16).toNat=⟨false,true,true,true⟩ by decide +kernel] at h
    exact h
  intro i
  rw [e,Nat.one_mul,Nat.add_zero]
  by_cases hi : 54≤i
  · rw [layout.blank _ _ _ hi]
    symm
    apply Nat.testBit_lt_two_pow
    exact Nat.lt_of_lt_of_le (show prior<2^54 by decide)
      (Nat.pow_le_pow_right (by decide) hi)
  have bits : ∀ i : Fin 54,
      layout key ⟨false,true,true,true⟩ i.val=prior.testBit i.val := by decide +kernel
  exact bits ⟨i,by omega⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
private theorem prior_check : ∀ d : Fin 53, ¬∀ i : Fin 9,
    (sweep 1 prior (511-d.val)).testBit (i.val+d.val+1)=(167:Nat).testBit i.val :=
  by decide +kernel

private theorem close {k : Nat} (lo : 459≤k) (hi : k<512) :
    ¬ alarm.fires (run (world (-1)) k) := by
  intro h
  let d : Fin 53 := ⟨511-k,by omega⟩
  apply prior_check d
  intro i
  have e := (alarm.iff _).mp h i i.isLt
  have j : (↑i.val:Int)-512*(-1)-k=↑(i.val+d.val+1:Nat) := by simp only [d];omega
  rw [world.at,j,previous.after k,Nat.one_mul,Nat.add_zero] at e
  rw [show 511-d.val=k by simp only [d];omega]
  exact e

theorem alarm.before (z : Int) (t : Nat) (h : 512*z+t<0) :
    ¬alarm.fires (run (world z) t) := by
  by_cases far : 512*z+t≤ -54
  · intro p
    have e := (alarm.iff _).mp p 0 (by decide)
    rw [world.at,(page.east z).after t _ (by omega)] at e
    contradiction
  let n := (-1-z).toNat
  have a : z+n= -1 := by unfold n;omega
  rw [show t=512*n+(t-512*n) by omega,run_add,world.after,a]
  exact close (by omega) (by omega)

theorem alarm.exact (z : Int) (t : Nat) :
    alarm.fires (run (world z) t) ↔ 512*z+t=0 := by
  by_cases future : 0≤z
  · obtain ⟨n,rfl⟩ : ∃ n : Nat, z=n := ⟨z.toNat,by omega⟩
    rw [world.natural,← run_add,event]
    omega
  by_cases prior : 512*z+t<0
  · exact ⟨fun h => False.elim (alarm.before z t prior h),by omega⟩
  let n := (-z).toNat
  have a : z+n=0 := by unfold n;omega
  rw [show t=512*n+(t-512*n) by omega,run_add,world.after,a,world.zero,event]
  omega

theorem crossing (z : Int) : alarm.eventually (world z) ↔ z≤0 := by
  constructor
  · rintro ⟨t,h⟩
    have a := (alarm.exact z t).mp h
    omega
  intro h
  exact ⟨(-512*z).toNat,(alarm.exact _ _).mpr (by omega)⟩

end Rule30.Rotor.Front.Pair.Compass.Four.Signed
