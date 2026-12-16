import Rule30.DoubleRelayBobbinTrack

/-! Select one residue of a finite bit string. The starting residue
for the second part of a concatenation accounts for the entire first
part, including any incomplete final group. -/
namespace Rule30.DoubleRelay.Bobbin.Track
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

def pick (M z : Nat) (w : Word) : Word :=
  List.ofFn fun i : Fin ((w.length+M-1-z)/M) => w[M*i.val+z]?.getD false

theorem pick_length (M z : Nat) (w : Word) :
    (pick M z w).length=(w.length+M-1-z)/M := List.length_ofFn

variable {M z : Nat}

theorem pick_index (h : 0<M) (z : Nat) (w : Word) (i : Nat) :
    i<(pick M z w).length ↔ M*i+z<w.length := by
  rw [pick_length,Nat.lt_div_iff_mul_lt h,Nat.mul_comm i M]
  omega

theorem pick_at_of_pos (h : 0<M) (z : Nat) (w : Word) (i : Nat) :
    (pick M z w)[i]?=w[M*i+z]? := by
  have p := pick_index h z w i
  rw [pick_length] at p
  rw [pick,List.getElem?_ofFn]
  split
  · rename_i t
    rw [List.getElem?_eq_getElem (p.mp t)]
    rfl
  · rename_i t
    exact (List.getElem?_eq_none (Nat.le_of_not_lt (mt p.mpr t))).symm

theorem pick_at (h : 0<M) (_l : z<M) (w : Word) (i : Nat) :
    (pick M z w)[i]?=w[M*i+z]? := pick_at_of_pos h z w i

theorem pick_replicate (M z n : Nat) (b : Bool) :
    pick M z (List.replicate n b)=List.replicate ((n+M-1-z)/M) b := by
  by_cases h : 0<M
  · apply List.ext_getElem?
    intro i
    rw [pick_at_of_pos h,List.getElem?_replicate,List.getElem?_replicate]
    simp only [show i<(n+M-1-z)/M ↔ M*i+z<n by
      rw [Nat.lt_div_iff_mul_lt h,Nat.mul_comm i M];omega]
  have e : M=0 := by omega
  apply List.ext_getElem?;intro i
  rw [List.getElem?_eq_none (by rw [pick_length,e,Nat.div_zero];omega),
      List.getElem?_eq_none (by rw [List.length_replicate,e,Nat.div_zero];omega)]

/-- The first selected site on or after the cut. -/
theorem pick_offset (h : 0<M) (l : z<M) (x : Word) :
    M*(pick M z x).length+z=x.length+(z+M-x.length%M)%M := by
  rw [pick_length]
  have e := Nat.div_add_mod x.length M
  have r := Nat.mod_lt x.length h
  by_cases a : z<x.length%M
  · have v : (x.length+M-1-z)/M=x.length/M+1 := by
      apply Nat.div_eq_of_lt_le
      · rw [Nat.succ_mul,Nat.mul_comm (x.length/M)];omega
      rw [Nat.succ_mul,Nat.succ_mul,Nat.mul_comm (x.length/M)];omega
    rw [v,Nat.mul_succ,Nat.mod_eq_of_lt (show z+M-x.length%M<M by omega)]
    omega
  have v : (x.length+M-1-z)/M=x.length/M := by
    apply Nat.div_eq_of_lt_le
    · rw [Nat.mul_comm (x.length/M)];omega
    rw [Nat.succ_mul,Nat.mul_comm (x.length/M)];omega
  rw [v,show z+M-x.length%M=z-x.length%M+M by omega,Nat.add_mod_right,
    Nat.mod_eq_of_lt (show z-x.length%M<M by omega)]
  omega

theorem pick_append (h : 0<M) (l : z<M) (x y : Word) :
    pick M z (x++y)=pick M z x ++ pick M ((z+M-x.length%M)%M) y := by
  apply List.ext_getElem?
  intro i
  rw [pick_at h l]
  by_cases p : i<(pick M z x).length
  · rw [List.getElem?_append_left p,pick_at h l,
      List.getElem?_append_left ((pick_index h z x i).mp p)]
  have q : x.length≤M*i+z := Nat.le_of_not_lt (mt (pick_index h z x i).mpr p)
  have v := Nat.mul_le_mul_left M (Nat.le_of_not_lt p)
  rw [List.getElem?_append_right (Nat.le_of_not_lt p),pick_at_of_pos h,
    List.getElem?_append_right q,Nat.mul_sub]
  have e := pick_offset h l x
  congr 1
  omega

theorem pick_length_of_dvd {N : Nat} (h : 0<M) (l : z<M) (w : Word)
    (v : w.length=N) (u : M ∣ N) : (pick M z w).length=N/M := by
  have e := pick_offset h l w
  rw [v,Nat.mod_eq_zero_of_dvd u,Nat.sub_zero,Nat.add_mod_right,Nat.mod_eq_of_lt l] at e
  rw [←Nat.add_right_cancel e,Nat.mul_div_cancel_left _ h]

end Rule30.DoubleRelay.Bobbin.Track
