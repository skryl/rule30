import Rule30.CouplerStripeValveProgram

/-! Two choices of the fixed target site suffice. Among the
first 2m high taps one choice gets at least m crossings. There is
also a single choice with no finite bound on the number received. -/
namespace Rule30.WriteChain.Valve
open Strip (stripe high low alternating)
open Halo (Start Rim Near Mark Span)
open Abacus
open Bridge
open Forge (focus)
open Rule30.Coupler
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

abbrev Mode := Fin 2

def count (v : Mode) : Nat → Nat
  | 0 => 0
  | n+1 => count v n + if lane (3+n)=v.val then 1 else 0

theorem sum (n : Nat) : count 0 n+count 1 n=n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [count,count]
    have g := (geometry (3+n)).1
    simp only [Fin.val_zero,show (1:Mode).val=1 by rfl]
    split <;> split <;> omega

theorem sufficient (m : Nat) : ∃v : Mode,m≤count v (2*m) := by
  have h := sum (2*m)
  by_cases u : m≤count 0 (2*m)
  · exact ⟨0,u⟩
  exact ⟨1,by omega⟩

theorem unbounded : ∃v : Mode,∀m : Nat,∃n : Nat,m≤count v n := by
  by_cases p : ∀m : Nat,∃n : Nat,m≤count 0 n
  · exact ⟨0,p⟩
  obtain ⟨k,g⟩ := Classical.not_forall.mp p
  refine ⟨1,fun m => ⟨m+k,?_⟩⟩
  have z : ¬k≤count 0 (m+k) := fun e => g ⟨m+k,e⟩
  have h := sum (m+k)
  omega

theorem present {v : Mode} {m n : Nat} (p : m<count v n) :
    ∃j<n,lane (3+j)=v.val ∧ count v j=m := by
  induction n with
  | zero => rw [count] at p;omega
  | succ n ih =>
    by_cases e : m<count v n
    · obtain ⟨j,l,f,g⟩ := ih e
      exact ⟨j,by omega,f,g⟩
    rw [count] at p
    split at p
    · exact ⟨n,by omega,by assumption,by omega⟩
    omega

theorem monotone (v : Mode) {j k : Nat} (l : j≤k) : count v j≤count v k := by
  induction k with
  | zero => rw [show j=0 by omega];exact Nat.le_refl _
  | succ k ih =>
    by_cases u : j=k+1
    · rw [u];exact Nat.le_refl _
    have h := ih (by omega)
    rw [count]
    omega

theorem chronological (v : Mode) {i j : Nat} (l : count v i<count v j) :
    tick (3+i)+1≤tick (3+j) := by
  apply order
  by_cases p : j≤i
  · have := monotone v p
    omega
  omega

end Rule30.WriteChain.Valve
