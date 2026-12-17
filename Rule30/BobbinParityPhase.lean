import Rule30.BobbinParityContact

/-! Some fixed phase supports unboundedly many full-degree ranks on one orbit. Every later cycle retains them. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Parity
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Ruler (frame)
open RawCounter (parity mixed)
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1300000

variable {x y : Row} {a b : Bool} {u v w : Word} {i j k m n p q r s t : Nat}

theorem rotate (f : Nat → Bool) (r : Nat) (h : ∀ m,f (m+r)=f m) (n : Nat) :
    parity (fun i => f (n+i)) r=parity f r := by
  have u := RawCounter.parity_add f n r
  have v := RawCounter.parity_add f r n
  rw [Nat.add_comm r] at v
  have g : (fun i => f (r+i))=f := by funext i;rw [Nat.add_comm,h]
  rw [g,Bool.xor_comm,u,Bool.xor_right_inj] at v
  exact v

variable (c : Clock)

theorem shifted (q n k : Nat) :
    mixed k (gate c (q+c.P*n) k)=mixed k (gate c q k) := by
  rw [localParity,localParity]
  have u : (fun m => control c (q+c.P*n) m k)=(fun m => control c q (n+m) k) := by
    funext m
    rw [control,control,state,state,show date c (q+c.P*n) m=date c q (n+m) by
      unfold date;rw [Nat.mul_add];omega]
  rw [u]
  exact rotate (fun m => control c q m k) _ (fun i => copied c q i k) n

theorem recurring (k : Nat) :
    ∃ q,q<c.P ∧ ∀ m,mixed k (gate c (q+c.P*m) k)=true := by
  obtain ⟨q,l,f⟩ := single c 0 k
  rw [Nat.zero_add] at f
  exact ⟨q,l,fun m => (shifted _ _ _ _).trans f⟩

theorem common :
    ∃ q,q<c.P ∧ ∀ n,∃ k,n≤k ∧ ∀ m,mixed k (gate c (q+c.P*m) k)=true := by
  apply Classical.byContradiction
  intro e
  have b (z : Nat) (u : z≤c.P) : ∃ n,∀ q<z,∀ k,n≤k → mixed k (gate c q k)≠true := by
    induction z with
    | zero => exact ⟨0,fun _ h => by omega⟩
    | succ z ih =>
      obtain ⟨n,h⟩ := ih (by omega)
      have r : ∃ n,∀ k,n≤k → mixed k (gate c z k)≠true := by
        apply Classical.byContradiction
        intro l
        refine e ⟨z,by omega,fun m => ?_⟩
        apply Classical.byContradiction
        intro f
        exact l ⟨m,fun k p g => f ⟨k,p,fun t => (shifted _ _ _ _).trans g⟩⟩
      obtain ⟨m,g⟩ := r
      refine ⟨n+m,fun q l k p => ?_⟩
      by_cases w : q=z
      · rw [w];exact g _ (by omega)
      exact h q (by omega) _ (by omega)
  obtain ⟨n,g⟩ := b c.P (Nat.le_refl _)
  obtain ⟨q,l,h⟩ := single c 0 n
  rw [Nat.zero_add] at h
  exact g _ l _ (Nat.le_refl _) h

end Rule30.ForwardLoom.Bobbin.Fifo.Parity
