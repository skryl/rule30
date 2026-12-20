import Rule30.BobbinRelayRailTwentyThreeResetSwitch

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Reset
open RingScan Carry Shadow.Control Counter Fifteen Fifteen.Branch.Pick
open Fifteen.Branch.Pick.Short.Growth Fifteen.Branch.Pick.Short
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
The computable target selectors can change at most 1280 times.
After they stabilize, a single initial cell controls an infinite
suffix of detectors on the same orbit. The existence proof does
not supply an effective bound on the last selector change.
-/

open Watch (probe expected alarm Arrival)
attribute [local irreducible] threshold

private theorem eventual (f : Nat → Nat) (mono : ∀{i j}, i≤j → f i≤f j)
    (n : Nat) (bound : ∀i,f i≤n) :
    ∃m,∀j≥m,f j=f m := by
  induction n with
  | zero =>
    exact ⟨0,fun j _ => Nat.le_antisymm (Nat.le_trans (bound j) (Nat.zero_le _))
      (mono (Nat.zero_le _))⟩
  | succ n ih =>
    by_cases h : ∃i,f i=n+1
    · obtain ⟨i,e⟩ := h
      exact ⟨i,fun j g => Nat.le_antisymm (Nat.le_trans (bound j) (Nat.le_of_eq e.symm)) (mono g)⟩
    apply ih
    intro i
    have z : f i≠n+1 := fun e => h ⟨i,e⟩
    have b := bound i
    omega

theorem stable (k : Nat) (a : Data) :
    ∃n,∀i≥n,threshold k a i=threshold k a n :=
  eventual (threshold k a) (ordered k a) 1281 (fun i => (found k a i).2.1)

theorem equal {k i j : Nat} {a : Data} (h : threshold k a i=threshold k a j) (s : Bool) :
    selected k a i s=selected k a j s := by
  rw [selected,selected,h]

theorem uniform (k : Nat) (a : Data) :
    ∃n,(∀i≥n, threshold k a i=threshold k a n) ∧
      (∀i≥n,∀t,probe (selected k a n false) i t=expected a i t) ∧
      (∀i,∃t,23*k+186*i<t ∧ Arrival (selected k a n true) a i t ∧
        ∀m,alarm (probe (selected k a n true) i (t+span k i*m))=true) := by
  obtain ⟨n,e⟩ := stable k a
  refine ⟨n,e,fun i h t => disabled k a n h t,?_⟩
  intro i
  by_cases h : i≤n
  · exact enabled k a n h
  have w := enabled k a i (Nat.le_refl _)
  rw [equal (e i (by omega)) true] at w
  exact w

theorem exterior (k : Nat) (w : List Bool) (i : Nat) (s : Bool) :
    (∀j,east k≤j → selected k (store w) i s j=board 0 (fun _ => false) j) ∧
    ∀j : Int,j< -372*↑w.length → selected k (store w) i s j=board 0 (fun _ => false) j := by
  have b := (found k (store w) i).2.1
  let r := threshold k (store w) i-1+s.toNat
  have l : r≤1281 := by
    unfold r;cases s <;> simp only [Bool.toNat_true,Bool.toNat_false] <;> omega
  constructor
  · intro j h
    have z := outside k (store w) r l j (by unfold east at h;omega)
    refine z.trans ?_
    rw [board,board,if_pos (by unfold east at h;omega),if_pos (by unfold east at h;omega)]
  intro j h
  have z := common k (store w) r j (by unfold cut east;omega)
  exact z.trans ((finite 0 w).2 j (by omega)).1

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Reset
