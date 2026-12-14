import Rule30.TransitActionCodes
import Rule30.TransitScratch
import Rule30.TransitFaithful
import Rule30.TransitCost

/-!
An exact count of the controllable action tables, and the resulting
length lower bound for a physical exterior covering every table on
one orbit. The count includes the independent time residue.
-/
namespace Rule30.Controlled.Exact.Codes
open Arithmetic
open Transit (Word Equivalent X path)
open Transit.Time (Short Plan)

theorem width_formula (i : Nat) : 3*width i = 2^(i+1)+1+i%2 := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    match i with
    | 0 => decide
    | 1 => decide
    | i+2 =>
      have h := ih i (by omega)
      rw [width,Nat.pow_succ _ (i+2),Nat.pow_succ _ (i+1)]
      omega

theorem offset_formula (m : Nat) : 3*offset m + 2 = 2^(m+1)+m+m/2 := by
  induction m with
  | zero => decide
  | succ m ih =>
    have e := width_formula m
    rw [offset,Nat.pow_succ _ (m+1)]
    omega

theorem count_formula (m : Nat) :
    3*countBits m + 2 = 2^(m+1)+m+m/2+3*(m-1).log2 := by
  unfold countBits Transit.Clock.bits
  have := offset_formula m
  omega

theorem cost {m l q r : Nat} {x : X} (s : Short x l) (p : Plan (l+m) q r)
    (full : ∀ w, ∃ t, Equivalent m (path x t) w) : countBits m ≤ q := by
  let t (i : Nat) := Classical.choose (full (indexWord m i))
  let f (i : Nat) := t i % 2^q
  have hit (i : Nat) : Equivalent m (path x (f i)) (indexWord m i) :=
    (Transit.Time.trunc s p _).trans (Classical.choose_spec (full _))
  have b (i : Nat) : f i < 2^q := Nat.mod_lt _ (Nat.pow_pos (by decide))
  obtain ⟨i,j,lt,le,e⟩ := Cascade.duplicate _ _ b
  apply Nat.le_of_not_gt
  intro bad
  have d : 2^(q+1) ≤ 2^(countBits m) := Nat.pow_le_pow_right (by decide) bad
  rw [Nat.pow_succ] at d
  have h : 0 < 2^q := Nat.pow_pos (by decide)
  have l : j < 2^(countBits m) := by omega
  have u := (hit i).symm
  rw [e] at u
  exact (Nat.ne_of_lt lt) (index_unique (Nat.lt_trans lt l) l (u.trans (hit j)))

theorem lower {m l : Nat} {x : X} (pos : 0 < m) (s : Short x l)
    (full : ∀ w, ∃ t, Equivalent m (path x t) w) :
    2*countBits m ≤ l+m+(l+m).log2+2 := by
  obtain ⟨q,r,p,h⟩ := Transit.Time.logarithmic (n:=l+m) (by omega)
  have := cost s p full
  omega

theorem count_thirteen : countBits 13 = 5470 := by
  have h := count_formula 13
  have lo : 3 ≤ Nat.log2 12 := (Nat.le_log2 (by decide)).mpr (by decide)
  have hi : Nat.log2 12 < 4 := (Nat.log2_lt (by decide)).mpr (by decide)
  rw [show Nat.log2 (13-1) = 3 from by change Nat.log2 12 = 3;omega] at h
  change 3*countBits 13 + 2 = 16412 at h
  omega

theorem thirteen {l : Nat} {x : X} (s : Short x l)
    (full : ∀ w, ∃ t, Equivalent 13 (path x t) w) : 10921 ≤ l := by
  apply Nat.le_of_not_gt
  intro no
  have e : Short x 10920 := fun i h => s _ (by omega)
  obtain ⟨q,r,p,h⟩ :=
    Transit.Time.tower.stretch (m:=10920+13) (by decide) (by decide +kernel)
  have b := cost e p full
  rw [count_thirteen] at b
  omega

end Rule30.Controlled.Exact.Codes
