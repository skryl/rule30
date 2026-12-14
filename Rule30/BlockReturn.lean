import Rule30.Writeback
import Rule30.Front
import Rule30.Plan.Packed

/-!
A finite table for a block in the right-moving frame. The table at
tick t sends each possible local state to its state at a common later
tick. Equal tables force exact return of all possible local states
between the two visits. The right boundary may change in the meantime.
-/
namespace Rule30.BlockReturn
open Plan.Packed Pulse Writeback

def Above (j : Int) (x y : Row) : Prop := ∀ i, j ≤ i → x i = y i

variable {x y z : Row} {j k : Int} {w t u T : Nat}

theorem Above.after (e : Above j x y) (t : Nat) : Above j (cell x t) (cell y t) :=
  fun i hi => light_cone (fun q lo _ => e q (by omega))

theorem Above.cancel (e : Above k x y) (h : Above j (cell x t) (cell y t)) :
    Above j x y := by
  by_cases same : x = y
  · exact fun i _ => congrFun same i
  obtain ⟨i,front⟩ := exists_rightmost (r:=k) same (fun q hq => e q (by omega))
  have less : i < j := by
    by_cases lt : i < j
    · exact lt
    exact (live front.1 front.2 t (h i (by omega))).elim
  exact fun q hq => front.2 q (by omega)

def patch (x : Row) (j : Int) (w word : Nat) : Row := fun i =>
  if j ≤ i ∧ i < j + w then word.testBit (i-j).toNat else x i

def encode (y : Row) (j : Int) (w : Nat) := pack (fun i => y (j+i)) w

theorem patch_high (x : Row) (j : Int) (w word : Nat) :
    Above (j+w) (patch x j w word) x := fun _ _ => if_neg (by omega)

theorem patch_exact (x y : Row) (j : Int) (w : Nat) {i : Int}
    (lo : j ≤ i) (hi : i < j+w) : patch x j w (encode y j w) i = y i := by
  rw [patch,if_pos ⟨lo,hi⟩,encode,pack_bit]
  simp only [if_pos, Bool.true_and,decide_eq_true_eq,decide_eq_true, show (i-j).toNat < w by omega,show j+↑(i-j).toNat=i by omega]

private def finalRow (x : Row) (j : Int) (w T t word : Nat) :=
  cell (patch (cell x t) j w word) (T-t)

def code (x : Row) (j : Int) (w T t : Nat) :=
  pack (fun k => finalRow x j w T t (k/w) (j+↑(k%w))) (w * 2^w)

def bound (w : Nat) := 2^(w * 2^w)

theorem small (x : Row) (j : Int) (w T t : Nat) : code x j w T t < bound w :=
  pack_lt _ _

theorem common {word : Nat} (eq : code x j w T t = code x j w T u)
    (left : t ≤ T) (right : u ≤ T) (fits : word < 2^w) :
    Above j (finalRow x j w T t word) (finalRow x j w T u word) := by
  intro i hi
  by_cases outside : j+w ≤ i
  · unfold finalRow
    rw [(patch_high _ _ _ _).after _ i outside,
      (patch_high _ _ _ _).after _ i outside,← step_rows,← step_rows,
      Nat.add_sub_of_le left,Nat.add_sub_of_le right]
  let k := (i-j).toNat
  have hk : k < w := by unfold k;omega
  have pos : 0 < w := by omega
  have lo : k+w*word < w*2^w := by
    have h := Nat.mul_le_mul_left w fits
    rw [Nat.mul_succ] at h
    omega
  have e := congrArg (fun v => Nat.testBit v (k+w*word)) eq
  simpa only [Nat.zero_add,Bool.true_and,decide_eq_true_eq,decide_eq_true, code,pack_bit,lo,Nat.add_mul_div_left _ _ pos,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hk,Nat.div_eq_of_lt hk,show j+↑k=i by unfold k;omega] using e

/-- The actual sites above the block continue unaltered. Any chosen
initial value of the block returns exactly at the second visit. -/
structure Returned (x : Row) (j : Int) (w t u : Nat) : Prop where
  order : t ≤ u
  same : ∀ y, Above (j+w) y (cell x t) →
    ∀ i, j ≤ i → i < j+w → cell y (u-t) i = y i

theorem Returned.right (h : Returned x j w t u)
    (e : Above (j+w) y (cell x t)) : Above (j+w) (cell y (u-t)) (cell x u) := by
  have z := e.after (u-t)
  rwa [← step_rows,Nat.add_sub_of_le h.order] at z

theorem returns (lt : t ≤ u) (endtime : u ≤ T)
    (eq : code x j w T t = code x j w T u) : Returned x j w t u := by
  constructor
  · exact lt
  intro y e i lo hi
  let word := encode y j w
  let a := patch (cell x t) j w word
  let b := patch (cell x u) j w word
  have full : Above j y a := by
    intro k hk
    by_cases lower : k < j+w
    · exact (patch_exact _ _ _ _ hk lower).symm
    exact (e k (by omega)).trans (patch_high _ _ _ _ k (by omega)).symm
  have moved : Above (j+w) (cell y (u-t)) (cell x u) := by
    have z := e.after (u-t)
    rwa [← step_rows,Nat.add_sub_of_le lt] at z
  have high : Above (j+w) (cell y (u-t)) b :=
    fun k hk => (moved k hk).trans (patch_high _ _ _ _ k hk).symm
  have low : Above j (cell (cell y (u-t)) (T-u)) (cell b (T-u)) := by
    rw [← step_rows,show u-t+(T-u) = T-t by omega]
    exact fun q hq => ((full.after (T-t)) q hq).trans
      (common (word:=word) eq (by omega) endtime (pack_lt _ _) q hq)
  exact (high.cancel low i lo).trans (patch_exact _ _ _ _ lo hi)

end Rule30.BlockReturn
