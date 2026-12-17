import Rule30.PentaTollSwiftWakeRing

/-!
One row contains all the digits simultaneously. Once a finite
prefix has settled, the raw bits on those rays take all possible
assignments exactly once in each block of 2^d five-tick samples.
The order of the assignments need not be ordinary binary order.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell.Ring
open ZeroReturn Carrier
set_option Elab.async false
set_option maxHeartbeats 1850000

variable {x : Row} {c : State}

noncomputable def Bank.read (b : Bank x c) (i t : Nat) := ray x t (b.cell i).site

theorem Bank.flip (b : Bank x c) (i t : Nat) (l : (b.cell i).tick≤t) :
    b.read i (t+5*2^i)=(!b.read i t) := by
  have g := complement (b.live.1 (b.pick i)).1 (b.rank i).2 l
  rw [(b.rank i).1] at g
  exact g

theorem Bank.intact (b : Bank x c) (i j t : Nat) (u : i<j) (l : (b.cell i).tick≤t) :
    b.read i (t+5*2^j)=b.read i t := by
  induction j generalizing t with
  | zero => omega
  | succ j ih =>
    by_cases v : i=j
    · subst j
      rw [←b.width]
      exact repeats (b.exact i).1 t l
    rw [Nat.pow_succ,←Nat.mul_assoc,Nat.mul_two,←Nat.add_assoc,
      ih _ (by omega) (by omega),ih _ (by omega) l]

theorem Bank.assign (b : Bank x c) (t d : Nat) (l : ∀ i,i<d → (b.cell i).tick≤t)
    (f : Nat → Bool) :
    ∃ m,m<2^d ∧ ∀ i,i<d → b.read i (t+5*m)=f i := by
  induction d with
  | zero => exact ⟨0,by decide,fun i h => by omega⟩
  | succ d ih =>
    obtain ⟨m,u,g⟩ := ih (fun i h => l i (by omega))
    by_cases a : b.read d (t+5*m)=f d
    · refine ⟨m,by rw [Nat.pow_succ];omega,fun i h => ?_⟩
      by_cases e : i=d
      · rw [e];exact a
      exact g i (by omega)
    refine ⟨m+2^d,by rw [Nat.pow_succ];omega,fun i h => ?_⟩
    rw [Nat.mul_add,←Nat.add_assoc]
    have z := l i h
    by_cases e : i=d
    · subst i
      rw [b.flip _ _ (by omega)]
      exact (show ∀ a b : Bool,a≠b → (!a)=b by decide) _ _ a
    exact (b.intact _ _ _ (by omega) (by omega)).trans (g i (by omega))

theorem Bank.different (b : Bank x c) (t d : Nat) (l : ∀ i,i<d → (b.cell i).tick≤t)
    {p : Nat} (a : 0<p) (h : p<2^d) :
    ∃ i,i<d ∧ b.read i (t+5*p)≠b.read i t := by
  induction d generalizing p with
  | zero => rw [Nat.pow_zero] at h;omega
  | succ d ih =>
    rw [Nat.pow_succ] at h
    have q : ∀ i,i<d → (b.cell i).tick≤t := fun i z => l i (by omega)
    rcases Nat.lt_trichotomy p (2^d) with v|v|v
    · obtain ⟨i,z,g⟩ := ih q a v
      exact ⟨i,by omega,g⟩
    · subst p
      exact ⟨d,by omega,by rw [b.flip _ _ (l d (by omega))];simp⟩
    obtain ⟨i,z,g⟩ := ih (p:=p-2^d) q (by omega) (by omega)
    have w := q _ z
    refine ⟨i,by omega,?_⟩
    rw [show t+5*p=t+5*(p-2^d)+5*2^d by omega,b.intact i d _ z (by omega)]
    exact g

theorem Bank.count (b : Bank x c) (d t : Nat) (l : (b.cell d).tick≤t) :
    (∀ i,i<d → b.read i (t+5*2^d)=b.read i t) ∧
    (∀ p,0<p → p<2^d → ∃ i,i<d ∧ b.read i (t+5*p)≠b.read i t) ∧
    (∀ f : Nat → Bool,∃ m,m<2^d ∧ ∀ i,i<d → b.read i (t+5*m)=f i) := by
  have v (i : Nat) (h : i<d) : (b.cell i).tick≤t := Nat.le_trans (b.ordered h).2.2 l
  exact ⟨fun i h => b.intact i d _ h (v _ h),fun _ a h => b.different t d v a h,
    fun f => b.assign t d v f⟩

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell.Ring
