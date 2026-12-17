import Rule30.TrackFlagDuoReport

/-! A counter saturated at five. Waiting for at least five quiet
pairs after the key prevents pauses in the same departure cluster
from masquerading as the end of a trial. -/
namespace Rule30.TrackFlag.Walk.Duo
set_option Elab.async false
set_option maxHeartbeats 1800000

abbrev Counter := Fin 6

def rise (c : Counter) (k : Bool) : Counter :=
  if c.val=0 then ⟨k.toNat,by cases k <;> decide⟩ else ⟨min 5 (c.val+1),by omega⟩

def count (f : Nat → Sight) : Nat → Counter
  | 0 => 0
  | t+1 => if f t=blank then rise (count f t) (key f t) else 0

theorem increment (c : Counter) (k : Bool) (n : Nat) (l : 0<n) (u : n≤5) :
    n≤(rise c k).val ↔ (n=1 ∧ k=true) ∨ max 1 (n-1)≤c.val := by
  cases k <;> unfold rise <;> split <;> simp <;> omega

theorem interval (f : Nat → Sight) (t n : Nat) (l : 0<n) (u : n≤5) :
    n≤(count f t).val ↔ ∃s,s+n≤t ∧ key f s=true ∧ ∀j,s≤j → j<t → f j=blank := by
  induction t generalizing n with
  | zero =>
    rw [count,Fin.val_zero]
    constructor
    · omega
    rintro ⟨s,h,_⟩
    omega
  | succ t ih =>
    rw [count]
    split
    · rename_i v
      rw [increment _ _ _ l u,ih _ (by omega) (by omega)]
      constructor
      · rintro (⟨z,k⟩|⟨s,h,k,b⟩)
        · exact ⟨t,by omega,k,fun j a d => by rwa [show j=t by omega]⟩
        refine ⟨s,by omega,k,?_⟩
        intro j a d
        by_cases e : j=t
        · rwa [e]
        exact b _ a (by omega)
      rintro ⟨s,h,k,b⟩
      by_cases a : s=t
      · exact .inl ⟨by omega,by rwa [←a]⟩
      exact .inr ⟨s,by omega,k,fun j r g => b _ r (by omega)⟩
    rename_i v
    rw [Fin.val_zero]
    constructor
    · omega
    rintro ⟨s,h,k,b⟩
    exact False.elim (v (b t (by omega) (by omega)))

def pulse (f : Nat → Sight) : Nat → Bool
  | 0 => false
  | t+1 => decide (5≤(count f t).val ∧ f t=tip ∧ f (t+1)=peak)

theorem pulseEq (f : Nat → Sight) (t : Nat) :
    pulse f (t+1)=true ↔ report f t := by
  rw [pulse,decide_eq_true_eq,interval _ _ 5 (by decide) (by decide),report]

end Rule30.TrackFlag.Walk.Duo
