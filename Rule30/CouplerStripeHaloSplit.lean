import Rule30.CouplerStripeHaloLanes
import Rule30.CouplerStripeHaloWrite

/-! No bounded menu selected at loading can predict the subsequent
physical spacings, even with the exact endpoint and all future
ticks from an arbitrary fixed neighborhood of the right light front. -/
namespace Rule30.WriteChain.Halo
open Strip
open Rule30.Coupler
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def cut (m : Nat) := 4+2*(3*m+1)+2

theorem split {m j n : Nat} (a : m<j) (b : j≤n) :
    Span (run (lane m n) (cut m)) (wall n-6) ∧
    Span (run (lane j n) (cut m)) (wall n-8) := by
  have h : Mark (run (lane m n) (cut m)) (5+(3*m+1)+0) false false := by
    apply atCount m false false (padTo m n) (3*m+1) 2 0 false false
      (Nat.le_refl _) (by decide)
    rw [Nat.sub_self]
    exact ⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩
  have p : Mark (run (lane j n) (cut m)) (5+(3*m+1+1)+0) false false := by
    rw [cut,show 4+2*(3*m+1)+2=4+2*(3*m+1+1)+0 by omega]
    apply atCount j false false (padTo j n) (3*m+1+1) 0 0 false false
      (by omega) (by decide)
    rw [show 3*j+1-(3*m+1+1)=(3*j+1-(3*m+1+1)-1)+1 by omega]
    exact ⟨rfl,positive _ _ _⟩
  exact ⟨h.span ((start _ _ _ _).1.future _)
      (by rw [boundary (by omega : m≤n)];unfold cut wall;omega),
    p.span ((start _ _ _ _).1.future _)
      (by rw [boundary b];unfold cut wall;omega)⟩

private theorem tooMany (n : Nat) (f : Nat → Nat) (a : ∀i≤n,f i<n)
    (b : ∀i j,i<j → j≤n → f i≠f j) : False := by
  induction n generalizing f with
  | zero => exact Nat.not_lt_zero _ (a 0 (Nat.le_refl _))
  | succ n ih =>
    let g := fun i => if f i=n then f (n+1) else f i
    apply ih g
    · intro i l
      have t := a i (by omega)
      have u := a (n+1) (by omega)
      have d := b i (n+1) (by omega) (by omega)
      unfold g
      split <;> omega
    intro i j l p
    have t := b i j l (by omega)
    have u := b i (n+1) (by omega) (by omega)
    have w := b j (n+1) (by omega) (by omega)
    unfold g
    split <;> split <;> omega

/-- A finite tag may be chosen from the whole input in any manner.
The predictor is arbitrary, with no effectiveness or time bound. -/
theorem unscheduled (k n : Nat) (tag : Row → Fin n)
    (predict : Nat → Fin n → (Nat → Nat → Bool) → Nat → Nat → Prop) :
    ¬∀i v t d,
      let m := blocks i
      let x := field m false false v
      let r := endpoint m v
      Span (run x t) d ↔ predict r (tag x) (east x r k) t d := by
  intro ok
  let N := blocks n+k
  let f := fun i => tag (lane (blocks i) N)
  apply tooMany n (fun i => (f i).val) (fun i _ => (f i).isLt)
  intro i j a b e
  have z : blocks i<blocks j := by unfold blocks;omega
  have p : blocks j+k≤N := by unfold N blocks;omega
  have q : blocks i+k≤N := by omega
  have d : tag (lane (blocks i) N)=tag (lane (blocks j) N) := Fin.ext e
  have h (u : Nat) (l : blocks u+k≤N) :
      Span (run (lane (blocks u) N) (cut (blocks i))) (wall N-6) ↔
      predict (wall N) (tag (lane (blocks u) N)) (east (lane (blocks u) N) (wall N) k)
        (cut (blocks i)) (wall N-6) := by
    have g := ok u (padTo (blocks u) N) (cut (blocks i)) (wall N-6)
    dsimp only at g
    rw [boundary (by omega : blocks u≤N)] at g
    exact g
  obtain ⟨s,u⟩ := split z (show blocks j≤N by omega)
  have g := (h i q).mp s
  rw [d,sameEast q p] at g
  have r := u.unique ((h j p).mpr g)
  unfold wall at r
  omega

end Rule30.WriteChain.Halo
