import Rule30.BobbinRelayRailTwentyThreeParallelFieldWriteTallyFlow

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
Three ticks before each nominal boundary, one raw sample
detects the first crossing from nonnegative to negative. Its
position and date depend only on the slot number. Recovering
the complete signed count is unnecessary for this detector.
-/

namespace Field.Write.Tally
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x y s : Tape} {n i j k : Nat} {b c d sub : Bool}


variable (m a : Bits) (c : Bool)

def alarm (j : Nat) :=
  Rule30.run (row (board m a c)) (228*j+225) (-127-108*↑j)

theorem unit (j : Nat) : value m a c j-1≤value m a c (j+1) := by
  rw [value]
  cases m j <;> cases a j <;> simp <;> omega

theorem test (j : Nat) (l : 0≤value m a c j) :
    alarm m a c j=true ↔ value m a c (j+1)<0 := by
  let k := 19*j+18
  have h := unit m a c j
  have t := exactValue m a c (j+1)
  have p : k≤index m a c (j+1) := by unfold k index;omega
  have v := found m a c p
  rw [show 12*k+9=228*j+225 by unfold k;omega] at v
  have r : (-127:Int)-108*↑j=↑(228*j+225:Nat)-↑(port (j+1)) := by unfold port;omega
  rw [alarm,r]
  change Machine.sample _ _ _=true ↔ _
  rw [v,beq_iff_eq]
  unfold index k
  omega

theorem through (k : Nat) :
    (∀j<k,alarm m a c j=false) ↔ ∀j≤k,0≤value m a c j := by
  induction k with
  | zero =>
    simp [value]
  | succ k ih =>
    constructor
    · intro h j l
      have e := ih.mp (fun i g => h i (by omega))
      by_cases r : j≤k
      · exact e j r
      have u := test m a c k (e k (Nat.le_refl _))
      rw [h k (Nat.lt_succ_self _)] at u
      simp only [Bool.false_eq_true,false_iff] at u
      rw [show j=k+1 by omega]
      omega
    · intro h j l
      have t := test m a c j (h j (by omega))
      have e := h (j+1) (by omega)
      cases p : alarm m a c j
      · rfl
      have bad := t.mp p
      omega

theorem eventual :
    (∃j,alarm m a c j=true) ↔ ∃k,value m a c k<0 := by
  constructor
  · rintro ⟨j,h⟩
    by_cases l : 0≤value m a c j
    · exact ⟨j+1,(test m a c j l).mp h⟩
    exact ⟨j,by omega⟩
  rintro ⟨k,p⟩
  apply Classical.byContradiction
  intro h
  have n : ∀j<k,alarm m a c j=false := by
    intro j _
    cases e : alarm m a c j
    · rfl
    exact False.elim (h ⟨j,e⟩)
  have v := (through m a c k).mp n k (Nat.le_refl _)
  omega

end Field.Write.Tally

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
