import Rule30.CopperGuardFarMirror

/-! An immediate release and its single-cell veto. Every site
six or more cells east of the gate is left unchanged. -/
namespace Rule30.Copper.GuardFar
open Rotor.Front.Pair.Compass.Queue.Flare
open Coupler.Wicket (Ready Low FirstLow Gate fire before)
set_option maxRecDepth 8192
set_option Elab.async false
set_option maxHeartbeats 430000
open Coupler.Wicket (veto inhibited firstLow)
open Coupler.Wicket.Compact (Survives width transfer limit Same)
open Center.Reverse (word)
open Mill (slide slideRun slideWord)

variable {x y z E : Row} {q a d i j : Int} {t k : Nat}

def plant (a : Int) (x : Row) : Row := fun j =>
  if j<a then bit (2+(j-a))
  else if j<a+6 then Nat.testBit 54 (j-a).toNat
  else x j

theorem east (a : Int) (x : Row) (l : a+6≤j) : x j=plant a x j := by
  rw [plant,if_neg (by omega),if_neg (by omega)]

theorem release (a : Int) (x : Row) : Ready (plant a x) a ∧ FirstLow (plant a x) a 0 := by
  have b : Base (plant a x) a 2 := fun j l => by rw [plant,if_pos l]
  have r (j : Nat) (l : j<6) : plant a x (a+↑j)=Nat.testBit 54 j := by
    rw [plant,if_neg (by omega),if_pos (by omega),show (a+↑j-a).toNat=j by omega]
  have p : word (plant a x) a 6=54 := by
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases h : j<6
    · rw [Center.word_bit _ _ h,r j h]
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Center.Reverse.short ..)
      (Nat.pow_le_pow_right (by decide) (by omega))),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 54<2^6)
        (Nat.pow_le_pow_right (by decide) (by omega)))]
  have v : word (plant a x) a 4=6 := by
    rw [←Port.shrink _ _ 6 _ (by decide),p]
  have z : plant a x (a+3)=false := by simpa using r 3 (by decide)
  have y : plant a x (a+4)=true := by simpa using r 4 (by decide)
  have g : fire (plant a x) a := Or.inl ⟨v,y⟩
  exact ⟨⟨⟨b,Or.inl v⟩,iff_of_true g z,fun _ => p⟩,z,fun _ l => by omega⟩

theorem change (h : Tail E x) (l : a+6≤i-↑t) :
    let z := plant a x
    Tail E z ∧ Tail E (veto z a) ∧ View x z i t ∧ View x (veto z a) i t := by
  intro z
  have p (j : Int) (u : i-↑t≤j) : x j=z j := east _ _ (by omega)
  have r (j : Int) (u : i-↑t≤j) : x j=veto z a j := by
    rw [veto,if_neg (by omega),p j u]
  exact ⟨sameEast h p,sameEast h r,copied p,copied r⟩

end Rule30.Copper.GuardFar
