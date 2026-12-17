import Rule30.PentaTollSwiftWakeThirdPacked

/-!
Each successful block check is a physical implication. A valid pair
of settled columns forces the next pair, advancing one column at a
cost of at most 20 ticks. The checks compose without a boundary input.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell.Third.Packed
open ZeroReturn
set_option Elab.async false
set_option maxHeartbeats 2000000

def Cross (q r : Pair 20) (d : Nat) :=
  ∀ ⦃x i s⦄,At x i s q → At x (i+↑d) (s+20*d) r

theorem step (q : Pair 20) (h : q.1≠nil 20) : Cross (back q) q 1 := by
  intro x i s g
  have e : Recurs (back q).1 (back q).2 q.2.bit := by
    intro t
    simp [back,localRule,Bool.xor_assoc]
  refine ⟨?_,Phase.next (by decide) g.1 g.2 h e⟩
  rw [show i+↑(1:Nat)-1=i by omega]
  exact g.2.later (by omega)

theorem append {q r u : Pair 20} {m n : Nat} (g : Cross q r m) (h : Cross r u n) :
    Cross q u (m+n) := by
  intro x i s f
  have v := h (g f)
  rwa [show i+↑(m+n:Nat)=i+↑m+↑n by omega,show s+20*(m+n)=s+20*m+20*n by omega]

theorem block {a b u v k d : Nat} (g : reverse a b d=(u,v)) (p : v≠0) (l : k<167) :
    Cross (pair u v k) (pair a b k) d := by
  induction d generalizing a b with
  | zero =>
    rw [reverse,Prod.mk.injEq] at g
    intro x i s f
    simpa [g.1,g.2] using f
  | succ d ih =>
    rw [reverse] at g
    split at g
    next e =>
      have z := ih g
      rw [preceding _ _ _ l] at z
      exact append z (step _ (active l e))
    next => exact (p (congrArg Prod.snd g).symm).elim

theorem concatenate (q : Nat → Pair 20) (r : Nat → Pair 20)
    (whole : ∀ k,k<167 → Cross (r k) (q k) 5044)
    (adjacent : ∀ k,k<166 → r k=q (k+1)) :
    Cross (r 166) (q 0) 842348 := by
  have across (k : Nat) (l : k<167) : Cross (r k) (q 0) (5044*(k+1)) := by
    induction k with
    | zero => exact whole _ l
    | succ k ih =>
      have g := ih (by omega)
      rw [adjacent _ (by omega)] at g
      rw [show 5044*(k+1+1)=5044+5044*(k+1) by omega]
      exact append (whole _ l) g
  exact across 166 (by decide)

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell.Third.Packed
