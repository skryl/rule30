import Rule30.TransitZeroCount
import Rule30.TransitGap

/-!
Cycles from different register orders can be combined. Require an
odd zero count on each strided column of each selected wave, and
enough distinct prefixes across the entire collection.
-/
namespace Rule30.Transit.Capacity
open Arithmetic Cuts

def column (v : Tape) (k s : Nat) : Nat → Bool
  | 0 => false
  | t+1 => column v k s t ^^ !v (s+t*k)

def Good (v : Tape) : Prop :=
  ∃ k, Wave v k ∧ ∀ s, ∃ p, (∀ i, v (i+p*k) = v i) ∧ column v k s p = true

theorem odd_column {v : Tape} (q : Good v) (s n : Nat) (x : X)
    (e : ∀ i, i < n → x.val i = v (s+i)) :
    ∃ y t, Near n x y ∧ Near n x (steps y t) ∧ parity y t = true := by
  obtain ⟨k,w,b⟩ := q
  obtain ⟨p,ret,odd⟩ := b s
  let u : Tape := fun i => v (s+i)
  have r : Wave u k := by
    intro i
    unfold u
    simp only [← Nat.add_assoc]
    exact w _
  let N := n+2*p+1
  let y := cut u N
  have hit (i : Nat) (hi : i < n) : x.val i = (steps y p).val i := by
    rw [e i hi,r.inside N p i (by unfold N;omega)]
    unfold u
    rw [← Nat.add_assoc,ret]
  have law (t : Nat) (ht : t ≤ p) : parity y t = column v k s t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [parity,column,ih (by omega),r.inside N t 0 (by unfold N;omega),Nat.zero_add]
  refine ⟨y,p,fun i hi => ?_,hit,(law _ (Nat.le_refl _)).trans odd⟩
  change x.val i = (if i < N then u i else false)
  rw [if_pos (by unfold N;omega)]
  exact e _ hi

/-- Each order may use any collection of good cycles. Only the
number of distinct n-bit starting words matters. -/
def ManyGood : Prop :=
  ∀ m, ∃ n w, (∀ t, Good (w t)) ∧ Exceeds w n 0 (cap m n)

theorem many_physical (h : ManyGood) : Physical := by
  apply odd_zeros_iff.mp
  intro m x
  obtain ⟨n,w,g,e⟩ := h m
  obtain ⟨s,a⟩ := covers e
  obtain ⟨t,k⟩ := a x.val
  exact odd_column (g t) s m x k

/-- A single order at which every seed has odd strided period gives
odd-time returns for all prefixes through that width. -/
theorem all_odd {k : Nat} (hk : 2 < k)
    (h : ∀ a, ∃ t, ∀ i, i < k → fill k hk a (i+(2*t+1)*k) = a i)
    {n : Nat} (le : n ≤ k) (x : X) :
    ∃ y t, Near n x y ∧ Near n x (steps y (2*t+1)) := by
  obtain ⟨t,d⟩ := h x.val
  let N := n+2*(2*t+1)
  let v := fill k hk x.val
  refine ⟨cut v N,t,fun i hi => ?_,fun i hi => ?_⟩
  · change x.val i = if i < N then v i else false
    rw [if_pos (by unfold N;omega)]
    exact (fill_initial _ _ _ _ (by omega)).symm
  · rw [(fill_wave k hk x.val).inside N _ i (by unfold N;omega)]
    exact (d i (by omega)).symm

end Rule30.Transit.Capacity
