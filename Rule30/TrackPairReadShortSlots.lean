import Rule30.TrackPairReadRetiming

/-! At slot e of a label of size n, reserve 9*16^(n+1) strobes.
All labels of length n finish before a constant times 256^n.
The decoder uses integer logarithms and shifts. -/
namespace Rule30.TrackPairRead.Short
open Rotor.Front.Pair.Compass
open Queue (Panel panel)
open Pulse (Word)
open Serial (scale slot width mark markSize capacity base)
set_option Elab.async false
set_option maxHeartbeats 2300000

def count (q : Panel) (e : Nat) := (e/scale q).log2/4
def pad (n : Nat) := 16*2^(4*n)
def span (q : Panel) (e : Nat) := pad (count q e)
def start (q : Panel) (e : Nat) := 9*e*span q e
def limit (q : Panel) (e : Nat) := 9*(e+1)*span q e
def guess (q : Panel) (t : Nat) := (t/(144*scale q)).log2/8
def epoch (q : Panel) (t : Nat) := t/(9*pad (guess q t))

variable {q : Panel} {e i n t : Nat} {z : Word}

theorem sizeAt (a : i<capacity q z) : count q (slot q z i)=z.length := by
  have l := congrArg List.length (Serial.valid a)
  unfold Serial.label at l
  rw [(Wide.unpacked ..).1] at l
  exact l

theorem positive (n : Nat) : 0<pad n := Nat.mul_pos (by decide) (Nat.two_pow_pos _)

theorem ascending {a b : Nat} (h : a≤b) : a.log2≤b.log2 := by
  by_cases d : a=0
  · rw [d,Nat.log2_zero];omega
  exact (Nat.le_log2 (by omega : b≠0)).mpr (Nat.le_trans (Nat.log2_self_le d) h)
theorem monotone {a b : Nat} (l : a≤b) : span q a≤span q b := by
  have v : 0<scale q := by unfold scale;omega
  have h := ascending ((Nat.le_div_iff_mul_le v).mpr (Nat.le_trans (Nat.div_mul_le_self a (scale q)) l))
  unfold span pad count
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))

theorem opened (q : Panel) (e : Nat) : start q e<limit q e :=
  Nat.mul_lt_mul_of_pos_right (by omega) (positive _)

theorem ordered {a b : Nat} (l : a≤b) : start q a≤start q b :=
  Nat.mul_le_mul (Nat.mul_le_mul_left _ l) (monotone l)

theorem separated {a b : Nat} (l : a<b) : limit q a≤start q b :=
  Nat.mul_le_mul (Nat.mul_le_mul_left _ l) (monotone (Nat.le_of_lt l))

theorem bounds (a : i<capacity q z) :
    scale q*2^(4*z.length)≤slot q z i ∧ slot q z i+1≤scale q*2^(4*z.length+1) := by
  constructor
  · rw [show 4*z.length=3*z.length+z.length by omega,Nat.pow_add,←Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left (width q z.length) (markSize z).1) (Nat.le_add_right ..)
  rw [show 4*z.length+1=3*z.length+(z.length+1) by omega,Nat.pow_add,←Nat.mul_assoc]
  have g := Nat.mul_le_mul_left (width q z.length) (markSize z).2
  rw [Nat.mul_succ] at g
  exact Nat.le_trans (Nat.add_le_add_left (Nat.lt_trans a (Serial.room q z).2.1) (base q z)) g

theorem band (a : i<capacity q z) :
    144*scale q*2^(8*z.length)≤start q (slot q z i) ∧
    limit q (slot q z i)≤144*scale q*2^(8*z.length+1) := by
  have d (k : Nat) : 9*(scale q*2^(4*z.length+k))*pad z.length=144*scale q*2^(8*z.length+k) := by
    rw [show 8*z.length+k=4*z.length+k+4*z.length by omega,Nat.pow_add 2 (4*z.length+k),
      show 144=9*16 from rfl,pad]
    ac_rfl
  rw [start,limit,span,sizeAt a,←d 1,show 144*scale q*2^(8*z.length)=9*(scale q*2^(4*z.length))*pad z.length from (d 0).symm]
  exact ⟨Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (bounds a).1),
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (bounds a).2)⟩

theorem inverse (a : i<capacity q z) (l : start q (slot q z i)≤t)
    (u : t<limit q (slot q z i)) : epoch q t=slot q z i := by
  obtain ⟨x,y⟩ := band a
  have p : 0<144*scale q := by unfold scale;omega
  have g : guess q t=z.length := by
    rw [Nat.mul_comm (144*scale q)] at x y
    have b := (Nat.le_div_iff_mul_le p).mpr (Nat.le_trans x l)
    have c := (Nat.div_lt_iff_lt_mul p).mpr (Nat.lt_of_lt_of_le u y)
    have nz := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) b)
    have left := (Nat.le_log2 nz).mpr b
    have right := (Nat.log2_lt nz).mpr c
    unfold guess
    omega
  rw [epoch,g]
  rw [start,span,sizeAt a,Nat.mul_comm 9,Nat.mul_assoc] at l
  rw [limit,span,sizeAt a,Nat.mul_comm 9,Nat.mul_assoc] at u
  have r := Nat.mul_pos (show 0<9 by decide) (positive z.length)
  have m := (Nat.le_div_iff_mul_le r).mpr l
  have h := (Nat.div_lt_iff_lt_mul r).mpr u
  omega

theorem origin (a : i<capacity q z) :
    epoch q (start q (slot q z i))=slot q z i :=
  inverse a (Nat.le_refl _) (opened ..)

end Rule30.TrackPairRead.Short
