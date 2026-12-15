import Rule30.TwoFeedbackFiveSplice

/-!
Each input has a known raw address. Up to twelve additional groups
of five idle rotations are enough to place that address on a zero
of the background, so the input there is positive.
-/
namespace Rule30.Two.Feedback.Five.Serial
open Recurrent Packet Plan.Packed Dwell

def site (p : Nat) : Int := -57*↑p-1

private def sample (k : Nat) := join 1 12238 ring ring >>> (3420-285*k)

private def mask : Nat → Nat
  | 0 => ones 12238
  | n+1 => mask n &&& sample n

private theorem checked : mask 13=0 := by decide +kernel

private theorem available (i : Nat) (hi : i<12238) :
    ∃ j, j<13 ∧ (sample j).testBit i=false := by
  apply Classical.byContradiction
  intro h
  have a (n : Nat) (hn : n≤13) : (mask n).testBit i=true := by
    induction n with
    | zero => rw [mask,ones_bit,decide_eq_true hi]
    | succ n ih =>
      have b : (sample n).testBit i=true := by
        cases e : (sample n).testBit i with
        | true => rfl
        | false => exact False.elim (h ⟨n,by omega,e⟩)
      rw [mask,Nat.testBit_and,ih (by omega),b];rfl
  have b := a 13 (by decide)
  rw [checked,Nat.zero_testBit] at b
  contradiction

private def offset (p : Nat) := ((179-57*(p:Int)-3420)%12238).toNat

private theorem read (p k : Nat) (hp : 16≤p) (hk : k<13) :
    profile (site (p+5*k))=(sample k).testBit (offset p) := by
  let phantom : Row := fun i => ring.testBit (i%12238).toNat
  have a : Has phantom 0 12238 ring := by
    intro i hi
    unfold phantom
    rw [show ((0+(i:Int))%12238).toNat=i by omega]
  have b : Has phantom (0+↑(12238:Nat)) 12238 ring := by
    intro i hi
    unfold phantom
    rw [show ((0+↑(12238:Nat)+(i:Int))%12238).toNat=i by omega]
  unfold site sample offset
  rw [Nat.testBit_shiftRight,a.append b _ (by omega),profile,if_pos (by omega),
    ground,if_pos (by omega)]
  unfold phantom
  apply congrArg ring.testBit
  rw [Int.zero_add,Int.natCast_add,Int.natCast_add,Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide : (12238:Int)≠0)),
    Int.add_emod_emod]
  congr 2
  omega

private def pick : Nat → Nat → Nat
  | _,0 => 0
  | p,k+1 => if profile (site p) then 1+pick (p+5) k else 0

private theorem pick_lt (p k : Nat) : pick p k≤k := by
  induction k generalizing p with
  | zero => rw [pick];omega
  | succ k ih =>
    rw [pick]
    have a := ih (p+5)
    split <;> omega

private theorem pick_ok (p : Nat) {j k : Nat} (hj : j≤k)
    (a : profile (site (p+5*j))=false) : profile (site (p+5*pick p k))=false := by
  induction k generalizing p j with
  | zero => rwa [pick,← show j=0 by omega]
  | succ k ih =>
    rw [pick]
    split
    · rename_i h
      cases j with
      | zero => simp only [Nat.mul_zero,Nat.add_zero,h] at a;contradiction
      | succ j =>
        rw [show p+5*(j+1)=p+5+5*j by omega] at a
        rw [show p+5*(1+pick (p+5) k)=p+5+5*pick (p+5) k by omega]
        exact ih (p+5) (by omega) a
    · simp_all

private def groups (p : Nat) := (939+654*(p+1)+284)/285

def pause (p : Nat) := if p=0 then 5
  else 5*groups p+5*pick (p+1+5*groups p) 12

theorem pause_multiple (p : Nat) : pause p%5=0 := by unfold pause;split <;> omega

theorem room (p : Nat) (h : 0<p) : 939+711*(p+1)≤57*(p+1+pause p) := by
  rw [pause,if_neg (by omega)]
  unfold groups
  omega

def position : Nat → Nat
  | 0 => 0
  | n+1 => position n+1+pause (position n)

theorem speed (n : Nat) : 57*position (n+1) ≤ 711*position n+5354 := by
  have t := pick_lt (position n+1+5*groups (position n)) 12
  rw [position,pause]
  split
  · omega
  unfold groups at *
  omega

theorem progress (n : Nat) : position n<position (n+1) := by rw [position];omega

theorem enough (n : Nat) : n≤position n := by
  induction n with
  | zero => omega
  | succ n ih => exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt ih (progress n))

theorem monotone {n m : Nat} (h : n≤m) : position n≤position m := by
  induction m with
  | zero => rw [show n=0 by omega];omega
  | succ m ih =>
    by_cases e : n=m+1
    · rw [e];omega
    exact Nat.le_trans (ih (by omega)) (Nat.le_of_lt (progress m))

theorem clear (n : Nat) : profile (site (position n))=false := by
  cases n with
  | zero => decide +kernel
  | succ n =>
    by_cases e : position n=0
    · rw [position,e];decide +kernel
    rw [position,pause,if_neg e,← Nat.add_assoc]
    let p := position n+1+5*groups (position n)
    have hp : 16≤p := by unfold p groups;omega
    obtain ⟨j,hj,a⟩ := available (offset p) (by unfold offset;omega)
    exact pick_ok p (by omega : j≤12) ((read _ _ hp hj).trans a)

end Rule30.Two.Feedback.Five.Serial
