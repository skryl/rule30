import Rule30.TrackGraftCollect

/-! At each turn the first i physical pairs generate exactly the
new symbols assigned to the first i pairs. This stronger invariant
identifies the children even in runs of indistinguishable zeroes. -/
namespace Rule30.TrackGraft
open HiddenTile.Ivy.Fifo (Word)
open TrackBrake (fuse)
open DoubleRelay.Bobbin
set_option Elab.async false

variable {d k n m : Nat}
def Group.outline (g : Group d) (m : Nat) : Nat → Word
  | 0 => tandem (g.heads.take m) g.bit
  | k+1 => if g.bit then copies m payload else List.replicate (m/2^k) false

theorem partial_group (g : Group d) (u : m≤2^d) (e : 2^d∣n) (l : k≤d+1)
    (f : Nat → Word) (h : ∀i p,g.pairs[i]?=some p → f i=part d (n+i) k p) :
    fuse f m=g.outline m k := by
  have r (i : Nat) (t : i<m) : g.pairs[i]?=some (g.free ⟨i,by omega⟩,g.bit) := by
    rw [Group.pairs,Group.heads,List.getElem?_eq_getElem (by simp;omega),List.getElem_map,
      List.getElem_ofFn]
  cases k with
  | zero =>
    have size : (g.heads.take m).length=m := by simp [Group.heads,Nat.min_eq_left u]
    rw [Group.outline]
    refine (congrArg (fuse f) size.symm).trans ?_
    apply TrackBrake.direct
    intro i a s
    have t : i<m := by have j := (List.getElem?_eq_some_iff.mp s).choose;omega
    rw [List.getElem?_take_of_lt t] at s
    have a0 : g.pairs[i]?=some (a,g.bit) := by rw [Group.pairs,List.getElem?_map,s];rfl
    rw [h _ _ a0];rfl
  | succ k =>
    rw [Group.outline]
    split
    · rename_i a
      apply uniform
      intro i t
      rw [h _ _ (r i t),a];rfl
    rename_i a
    have s : k≤d := by omega
    have div : 2^k∣n := Nat.dvd_trans (Nat.pow_dvd_pow 2 s) e
    apply sparse
    intro i t
    rw [h _ _ (r i t),part,if_neg (by omega),if_neg a,width]
    have b : k+1≤TrackBrake.depth d (n+i+1)+1 ↔ 2^k∣i+1 := by
      rw [Nat.succ_le_succ_iff,TrackBrake.layer _ _ _ s,show n+i+1=n+(i+1) by omega]
      exact (Nat.dvd_add_iff_right div).symm
    simp only [b]

theorem short (m : Nat) :
    (machine.walk true true (List.replicate m false)).2=List.replicate (m/2) false := by
  rcases show m=2*(m/2) ∨ m=2*(m/2)+1 by omega with h|h
  · exact (congrArg (fun n => (machine.walk true true (List.replicate n false)).2) h).trans
      (congrArg Prod.snd (contract _))
  rw [show List.replicate m false=List.replicate (2*(m/2)) false++[false] by
    rw [show [false]=List.replicate 1 false from rfl,List.replicate_append_replicate,←h]]
  rw [Weave.Machine.append,contract]
  exact List.append_nil _

theorem Group.sent (g : Group d) (u : m≤2^d) (k : Nat) :
    (machine.walk true true (g.outline m k)).2=g.outline m (k+1) := by
  cases k with
  | zero =>
    rw [outline,outline,tandem_walk,show (g.heads.take m).length=m by
      simp [Group.heads,Nat.min_eq_left u],Nat.pow_zero,Nat.div_one]
    cases g.bit
    · have h (n : Nat) : copies n [false]=List.replicate n false := by
        induction n with
        | zero => rfl
        | succ n ih => rw [show copies (n+1) [false]=false::copies n [false] from rfl,ih,
            List.replicate_succ]
      exact h _
    rfl
  | succ k =>
    rw [outline,outline]
    split
    · rw [regenerate]
    rw [short,Nat.div_div_eq_div_mul,Nat.pow_succ]

end Rule30.TrackGraft
