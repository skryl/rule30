import Rule30.HiddenBeaconArithmetic

/-!
Changing the physical sum at tick eight always releases a front.
Thus the edit turns every negative input positive. It does not
reverse the answer on the already active input.
-/
namespace Rule30.HiddenBeacon
open HiddenTile
open Ruler (frame)

def residual (a b : Bool) :=
  if b then if a then 0xe723 else 0xe700 else if a then 3 else 0x20

theorem remaining : ∀ a b, ∀ i : Fin 27,
    (middle a b true).testBit i.val = ((clock false 9).testBit ((i.val+9)%26) ^^
      (if i.val<11 then false else (residual a b).testBit (i.val-11))) := by
  decide +kernel

theorem far (s i : Int) (a b : Bool) (h : i<s-8 ∨ s+18<i) :
    observe s a b true i=field (s+3) 9 20 i := by
  have e : run (gate s a b) 8 i=run (gate s false false) 8 i := by
    apply light_cone
    intro j l r
    rw [installed,installed]
    simp [show j≠s by omega,show ¬(j=s+6 ∨ j=s+8 ∨ j=s+10) by omega]
  have u : frame (gate s false false) 8=field s 9 25 := by
    rw [oneStore,keeps,empty]
    rfl
  rw [observe,if_pos rfl,flip,decide_eq_false (show i≠s+8 by omega),Bool.xor_false,e]
  have v := congrFun u (i-8)
  rw [frame,show i-8+↑(8:Nat)=i by omega] at v
  rw [v,field,field,show i-8-s+↑(25:Nat)=i-(s+3)+↑(20:Nat) by omega]

theorem rerouted (s : Int) (a b : Bool) :
    Pulse (observe s a b true) (s+3) 9 20 (residual a b) := by
  intro i _
  by_cases h : i<s-8 ∨ s+18<i
  · rw [far s i a b h,field]
    split
    · rw [Bool.xor_false]
    have f : (residual a b).testBit (i-(s+3)).toNat=false := by
      apply Nat.testBit_lt_two_pow
      exact Nat.lt_of_lt_of_le (show residual a b < 2^16 by cases a <;> cases b <;> decide)
        (Nat.pow_le_pow_right (by decide) (by omega))
    rw [f,Bool.xor_false]
  let n := (i-(s-8)).toNat
  have hn : n<27 := by unfold n; omega
  have u := remaining a b ⟨n,hn⟩
  dsimp only at u
  have w := cut s a b true n hn
  rw [show s-8+↑n=i by unfold n;omega,u] at w
  rw [w,lane,show ((i-(s+3)+↑(20:Nat))%26).toNat=(n+9)%26 by unfold n;omega,
    show (i-(s+3)).toNat=n-11 by unfold n;omega]
  simp only [show (n<11) ↔ i<s+3 by unfold n;omega]

theorem turned {s : Int} (pos : 53≤s) (a b : Bool) :
    ∃ u, Alarm (run (observe s a b true) u) := by
  have v :
      Valid 9 20 (residual a b) (if b && !a then 46 else 72)
        (if b && !a then 42 else 59)
        (if a then 31 else if b then 91 else 9) := by
    cases a <;> cases b <;> decide +kernel
  obtain ⟨t,l,_⟩ := launched (rerouted s a b) (by decide) (by omega) v
  exact ⟨t,l⟩

end Rule30.HiddenBeacon
