import Rule30.CouplerStripeSelectBankVoteEastStripDrift
import Rule30.CouplerStripeSelectBankVoteEastStripSweep

/-! Beyond every requested index m, some high is present
within a bounded strip at every sufficiently late tick. Both
bounds depend only on m, even for an arbitrary eastern half-line. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Strip
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray Agree)
attribute [local irreducible] Carrier.ray

def width (m : Nat) := m+2*2^m+1

def settle (m : Nat) := 2^m-1+(2*2^m)*2^m+(m+2*2^m)+1

theorem support {x : Row} (h : Flow.Edge x 0) (m t : Nat) (l : settle m≤t) :
    ∃j : Nat,m≤j ∧ j≤width m ∧ ray x t j=true := by
  have b : 0<(2:Nat)^m := Nat.pow_pos (by decide)
  unfold settle at l
  rcases drift (base h m) b h (2*2^m) with f|⟨j,v,w,g⟩
  · obtain ⟨j,e,y,u⟩ := visible h b (following f (by omega : 2^m-1+(2*2^m)*2^m≤t))
    exact ⟨j,e,Nat.le_trans y (Nat.le_succ _),u⟩
  exact ⟨j,v,w,g _ l⟩

theorem many {x : Row} (h : Flow.Edge x 0) (n : Nat) :
    ∃s r : Nat,∀t : Nat,s≤t → ∃f : Nat → Nat,
      (∀i : Nat,i<n → f i≤r ∧ ray x t (f i)=true) ∧
      (∀a b : Nat,a<b → b<n → f a<f b) := by
  induction n with
  | zero => exact ⟨0,0,fun _ _ => ⟨fun _ => 0,fun _ v => False.elim (by omega),
      fun _ _ _ v => False.elim (by omega)⟩⟩
  | succ n ih =>
    obtain ⟨s,r,v⟩ := ih
    refine ⟨max s (settle (r+1)),width (r+1),?_⟩
    intro t l
    obtain ⟨f,b,e⟩ := v t (by omega)
    obtain ⟨j,z,w,g⟩ := support h (r+1) t (by omega)
    refine ⟨fun i => if i=n then j else f i,?_,?_⟩
    · intro i p
      dsimp only
      by_cases q : i=n
      · rw [if_pos q];exact ⟨w,g⟩
      rw [if_neg q]
      have u := b i (by omega)
      exact ⟨by omega,u.2⟩
    intro a c u y
    dsimp only
    rw [if_neg (by omega : a≠n)]
    by_cases k : c=n
    · rw [if_pos k]
      have d := b a (by omega)
      omega
    rw [if_neg k]
    exact e _ _ u (by omega)

end Rule30.WriteChain.Select.Bank.Vote.East.Strip
