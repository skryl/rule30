import Rule30.TagRelayApexBridgeFaultDual

/-! Run an arbitrary table stream with two independent schedules of one-cell faults. The initial row does not depend on either schedule. -/
namespace Rule30.TagRelay.Apex
open HiddenTile.Holly.Home.Sixteen (Nibble Ready)

open Sixteen.Switch (Table)
namespace Bridge.Fault.Dual
open Repeater (Mask)
set_option maxHeartbeats 1200000
variable {x v y : Row} {n t : Nat} {i : Nibble} {F : Nat → Table}

def label (F : Nat → Table) (b : Mask) (i : Nibble) : Nat → Nibble
  | 0 => i
  | n+1 => let j := F n (label F b i n)
           if b n then Repeater.Clear.silence j else j

def board (x : Row) (a b : Mask) : Nat → Row
  | 0 => x
  | n+1 => segment (board x a b n) (a n) (b n) L

def trial (x : Row) (a b : Mask) (t : Nat) :=
  segment (board x a b (t/L)) (a (t/L)) (b (t/L)) (t%L)

def none : Mask := fun _ => false

theorem atTick (x : Row) (a b : Mask) (n : Nat) (l : t<L) :
    trial x a b (L*n+t)=segment (board x a b n) (a n) (b n) t := by
  rw [trial,show (L*n+t)/L=n by unfold L Repeater.length at *;omega,
    show (L*n+t)%L=t by unfold L Repeater.length at *;omega]

theorem interval (x : Row) (a b : Mask) (n : Nat) (l : t≤L) :
    trial x a b (L*n+t)=segment (board x a b n) (a n) (b n) t := by
  by_cases e : t=L
  · rw [e,←Nat.mul_succ,←Nat.add_zero (L*(n+1)),atTick x a b (n+1) (by decide)]
    have z (u : Row) (r s : Bool) : segment u r s 0=u := by
      cases r <;> simp [segment,attempt,Loss.trial,run]
    rw [z,board]
  exact atTick x a b n (by omega)

theorem clean (x : Row) (t : Nat) : trial x none none t=run x t := by
  have d (n : Nat) : board x none none n=run x (L*n) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [board,ih,Nat.mul_succ,run_add]
      simp [segment,attempt,none]
  rw [trial,d,segment,if_neg (by simp [none]),attempt,if_neg (by simp [none]),←run_add,Nat.div_add_mod]

open Beacon.Long (program)

theorem resume (g : Ready x (Stream.tape (program F) 0) i) (a b : Mask) (n : Nat) :
    Ready (board x a b n) (Stream.tape (program F) n) (label F b i n) := by
  induction n with
  | zero => exact g
  | succ n ih =>
    rw [board,label]
    exact advance (F n) ⟨ih.base.trans (Stream.installed (program F) n),ih.word⟩ _ _

theorem active (g : Ready x (Stream.tape (program F) 0) i) (a b : Mask) (n : Nat) :
    Ready (board x a b n) ((compile (F n)).tape (Stream.tape (program F) (n+1)))
      (label F b i n) :=
  ⟨(resume g a b n).base.trans (Stream.installed (program F) n),(resume g a b n).word⟩

theorem restored (g : Ready x (Stream.tape (program F) 0) i) (a b : Mask) (n : Nat) :
    Ready (trial x a b (L*n)) (Stream.tape (program F) n) (label F b i n) := by
  rw [←Nat.add_zero (L*n),atTick x a b n (by decide)]
  have z (u : Row) (r s : Bool) : segment u r s 0=u := by
    cases r <;> simp [segment,attempt,Loss.trial,run]
  rw [z]
  exact resume g a b n

/-- For the same late faults, the early faults modify exactly nineteen
sensor readings per genuine strike and never affect any other visit. -/
theorem difference (g : Ready x (Stream.tape (program F) 0) i) (a b : Mask)
    (n : Nat) (l : t<L) :
    trial x a b (L*n+t) sensor≠trial x none b (L*n+t) sensor ↔
      label F b i n=5 ∧ a n=true ∧ t∈changes := by
  have u := active g a b n
  have v := active g none b n
  have same : run (board x a b n) t sensor=run (board x none b n) t sensor := by
    by_cases h : t=2115
    · subst t
      rw [(audibleCompile (F n)).2.1 u,(audibleCompile (F n)).2.1 v]
    exact (audibleCompile (F n)).2.2 u v (Nat.le_of_lt l) h
  rw [atTick _ _ _ _ l,atTick _ _ _ _ l,safe _ _ _ (by omega),safe _ _ _ (by omega),
      show attempt (board x none b n) (none n) t=run (board x none b n) t by rfl,
      ←same]
  exact perturbation (F n) u (a n) (Nat.le_of_lt l)

end Bridge.Fault.Dual


end Rule30.TagRelay.Apex
