import Rule30.TrackLyricWestProbeTaps

/-! Return to ordinary coordinates. Each chip is driven only by
its previous record, the left carry and the existing mirror. A
unit-speed pulse from the anchor marks the last tap using a single
two-bit local comparison. -/
namespace Rule30.TrackLyric.West.Probe.Sync.Relay.Grid.Ripple
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 1500

variable {i j m t x : Nat}

theorem virgin (x : Nat) : array 0 (x+1)=through false := by rw [array,if_neg (by omega)]
theorem root (t : Nat) : array (t+1) 0=plus (array t 0) true := by
  have c : carry 0 (t+1)=true := by simp [carry]
  simp only [array,Nat.zero_le,if_true,Nat.sub_zero,row]
  rw [←c,countUp]

theorem quiet (x : Nat) : (row x 0).output=false := by
  cases x with
  | zero => rw [row,counter];rfl
  | succ => rw [row];rfl

theorem forward (t x : Nat) :
    array (t+1) (x+1)=gate (array t (x+1)) (array t x).output
      (Relay.mirror (x+1) (t+1)) := by
  by_cases a : x+1≤t
  · rw [array,if_pos (by omega),array,if_pos a,array,if_pos (by omega),
      show t+1-(x+1)=t-(x+1)+1 by omega,row,
      show x+1+(t-(x+1)+1)=t+1 by omega,show t-(x+1)+1=t-x by omega]
  rw [array,array,if_neg a,array]
  by_cases e : x=t
  · subst x
    rw [if_pos (by omega),if_pos (by omega),Nat.sub_self,Nat.sub_self,row,quiet];rfl
  rw [if_neg (by omega),if_neg (by omega)];rfl

theorem segment (x : Nat) : ∃i,site i≤x ∧ x<site (i+1) := by
  induction x with
  | zero => exact ⟨0,Nat.le_refl _,growing 0⟩
  | succ x ih =>
    obtain ⟨j,l,u⟩ := ih
    by_cases h : x+1=site (j+1)
    · exact ⟨j+1,by omega,by rw [h];exact growing _⟩
    exact ⟨j,by omega,by omega⟩

theorem mono (l : i≤j) : site i≤site j := by
  induction l with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_of_lt (growing _))

theorem ordered : site i≤site j ↔ i≤j := by
  refine ⟨?_,mono⟩
  intro a
  by_cases g : j<i
  · have b := mono (show j+1≤i by omega)
    have := growing j
    omega
  omega

theorem chip (i t : Nat) : row (site i) t=current i t := by
  rw [bank i _ (Nat.le_refl _) (growing i),if_pos rfl]

theorem exposed (h : 2^i≤t) : array (t+site i) (site i)=counter i t := by
  rw [array,if_pos (by omega),Nat.add_sub_cancel,chip,current,if_pos (.inr h)]

theorem terminalCount (m i : Nat) :
    (counter i (2^(m+1))).count.val=2 ↔ i=m := by
  change min (2^(m+1)/2^i) 3=2 ↔ _
  have p := Nat.two_pow_pos i
  constructor
  · intro h
    have l := (Nat.le_div_iff_mul_le p).mp (by omega : 2≤2^(m+1)/2^i)
    have u := (Nat.div_lt_iff_lt_mul p).mp (by omega : 2^(m+1)/2^i<3)
    by_cases e : m<i
    · have := Nat.pow_le_pow_right (by decide : 0<2) (show m+1≤i by omega)
      omega
    by_cases g : i<m
    · have := Nat.pow_le_pow_right (by decide : 0<2) (show i+2≤m+1 by omega)
      rw [Nat.pow_succ,Nat.pow_succ] at this
      omega
    omega
  intro h
  subst m
  rw [Nat.pow_succ,Nat.mul_div_cancel_left _ p];rfl

def endBit (c : Chip) := decide (c.count.val=2)

theorem fence (m x : Nat) :
    endBit (array (2^(m+1)+x) x)=true ↔ x=site m := by
  rw [endBit,decide_eq_true_eq,array,if_pos (Nat.le_add_left ..),Nat.add_sub_cancel]
  constructor
  · intro h
    obtain ⟨i,l,u⟩ := segment x
    rw [bank _ _ l u] at h
    split at h
    next e =>
      rw [current] at h
      split at h
      · rw [(terminalCount m i).mp h] at e;exact e
      contradiction
    contradiction
  intro e
  subst x
  rw [chip,current,if_pos (.inr (Nat.pow_le_pow_right (by decide) (Nat.le_succ m)))]
  exact (terminalCount ..).mpr rfl

end Rule30.TrackLyric.West.Probe.Sync.Relay.Grid.Ripple
