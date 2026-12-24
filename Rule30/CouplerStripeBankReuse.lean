import Rule30.CouplerStripeBankResult

/-! The actual return includes the whole stored word. On the next tick an independent pair of farther register cells uses the controlled result as a physical operand. -/
namespace Rule30.WriteChain.Bank
open Duplex (Bits Code First date)
open Rule30.Coupler
open Coupler.Stripe (ray Tail)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

def length (w a b : Nat) := cycle w (2*a) (2*b+1)

variable {w : Nat}

theorem reuse (p : 2≤w) (a b : Nat) (y : Row) (n t : Nat) (i : Int)
    (l : 10-↑w≤i) :
    ray (encode w a b y) (length w a b*n+t) i=ray (encode w a b y) t i := by
  rw [layout p]
  exact again _ _ _ _ _ _ _ l

/-- The claim compares to the original orbit, without a clock restart or edit. -/
theorem restored (p : 2≤w) (a b : Nat) (y : Row) (n : Nat) (i : Int) (l : range w i) :
    ray (encode w a b y) (length w a b*n) i=y i := by
  have q := reuse p a b y n 0 i l.1
  rw [Nat.add_zero,Stripe.atZero,encode,if_pos l.2] at q
  exact q

theorem next (p : 4≤w) (a b : Nat) (y : Row) (n : Nat) :
    ray (encode w a b y) (length w a b*n+(endAt w a b+1)) 6=
      (y 6 ^^ (y 7 || (y 8 ^^ (test a b && y 9)))) := by
  have g := result (w:=w) (by omega) a b y
  rw [reuse (by omega) _ _ _ _ _ _ (by omega),Stripe.onRay,
    show (6:Int)+1=7 by decide,show (6:Int)+2=8 by decide,
    g.stable 6 (by unfold range;omega) (by decide),
    g.stable 7 (by unfold range;omega) (by decide),g.target]
  rfl

theorem arbitrarilyLate (p : 4≤w) (a b : Nat) (y : Row) (L : Nat) :
    ∃t,L<t ∧ (∀i,range w i → ray (encode w a b y) t i=y i) ∧
      ray (encode w a b y) (t+(endAt w a b+1)) 6=
        (y 6 ^^ (y 7 || (y 8 ^^ (test a b && y 9)))) := by
  obtain ⟨n,l⟩ := unbounded w (2*a) (2*b+1) L
  exact ⟨_,l,restored (by omega) _ _ _ n,next p _ _ _ n⟩

end Rule30.WriteChain.Bank
