import Rule30.PentaTollSwiftWakeAdder

/-!
The entire western prefix through ray 117 recurs every twenty ticks.
Through ray 113 ten suffice. One packed comparison of prefixes for
each width suffices because agreement propagates in this frame.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell.Adder
open Carrier ZeroReturn.GrowingGate
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

def clip (b c : Bool) (t j : Nat) := (bits b c t >>> (1904-j)) % 2^(j+1)

theorem clipBit (b c : Bool) (t j : Nat) (i : Int) (w : t≤630) (e : j≤117)
    (l : 0≤i) (u : i≤↑j) : (clip b c t j).testBit (↑j-i).toNat=ray (input b c) t i := by
  rw [clip,Nat.testBit_mod_two_pow,decide_eq_true (by omega),Bool.true_and,
    Nat.testBit_shiftRight,show 1904-j+(↑j-i).toNat=(1904-i).toNat by omega]
  exact accurate _ _ _ _ (by omega) (by omega)

theorem prefixEq (b c : Bool) (p j : Nat) (a : p≤20) (e : j≤117) (g : p%5=0)
    (z : clip b c (610+p) j=clip b c 610 j) :
    Agree j (ray (input b c) (610+p)) (ray (input b c) 610) := by
  intro i l
  by_cases h : i≤0
  · rw [(left b c).after _ i h,(left b c).after _ i h,rest (show (610+p)%5=0 by omega),
      rest (show 610%5=0 by decide)]
  rw [←clipBit b c _ j i (by omega) e (by omega) l,z,
    clipBit b c _ j i (by omega) e (by omega) l]

theorem periodic (b c : Bool) {t : Nat} (l : 610≤t) :
    Agree 117 (ray (input b c) (t+20)) (ray (input b c) t) ∧
    Agree 113 (ray (input b c) (t+10)) (ray (input b c) t) := by
  have table : ∀ b c : Bool,clip b c 630 117=clip b c 610 117 ∧
      clip b c 620 113=clip b c 610 113 := by decide +kernel
  have a := (prefixEq b c 20 117 (by decide) (by decide) (by decide) (table b c).1).after (t-610)
  have v := (prefixEq b c 10 113 (by decide) (by decide) (by decide) (table b c).2).after (t-610)
  rw [←Carrier.add,←Carrier.add,show 610+20+(t-610)=t+20 by omega,Nat.add_sub_of_le l] at a
  rw [←Carrier.add,←Carrier.add,show 610+10+(t-610)=t+10 by omega,Nat.add_sub_of_le l] at v
  exact ⟨a,v⟩

theorem again (b c : Bool) {t : Nat} (l : 610≤t) (m : Nat) :
    Agree 117 (ray (input b c) (t+20*m)) (ray (input b c) t) := by
  induction m with
  | zero => intro i _;simp
  | succ m ih =>
    intro i u
    rw [Nat.mul_succ,←Nat.add_assoc,(periodic b c (by omega)).1 i u,ih i u]

theorem settled (b c : Bool) {t : Nat} {j : Int} (l : 610≤t) (e : j≤117) (w : -600≤j) :
    ray (input b c) t j=atRay b c (610+(t-610)%20) j := by
  have v := again b c (show 610≤610+(t-610)%20 by omega) ((t-610)/20) j e
  rw [show 610+(t-610)%20+20*((t-610)/20)=t by omega] at v
  rw [v,accurate _ _ _ _ (by omega) (by omega)]

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell.Adder
