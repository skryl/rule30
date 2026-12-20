import Rule30.BobbinRelayRecPhysical

/-!
A single physical edit travels along the right edge of its light cone
for all time. The two rows agree strictly ahead of that edge and may
be unrelated behind it. No hypothesis on the background is needed.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rec

def Edge (x y : Row) (p : Int) : Prop :=
  y p=(!(x p)) ∧ ∀i,p<i → y i=x i

theorem Edge.next {x y : Row} {p : Int} (h : Edge x y p) :
    Edge (step x) (step y) (p+1) := by
  constructor
  · rw [step,step,show p+1-1=p by omega,h.1,h.2 _ (by omega),h.2 _ (by omega)]
    exact (by decide : ∀a b c,localRule (!a) b c=(!localRule a b c)) _ _ _
  intro i l
  rw [step,step,h.2 _ (by omega),h.2 _ (by omega),h.2 _ (by omega)]

theorem Edge.evolve {x y : Row} {p : Int} (h : Edge x y p) (d : Nat) :
    Edge (run x d) (run y d) (p+↑d) := by
  induction d with
  | zero => simpa [run]
  | succ d ih =>
    rw [run,run,show p+↑(d+1:Nat)=p+↑d+1 by omega]
    exact ih.next

theorem front (x : Row) (t : Nat) (p : Int) (d : Nat) :
    let y := trial x t p (!(run x t p))
    run y d (p+↑d)=(!(run x (t+d) (p+↑d))) ∧
      ∀i : Int,p+↑d<i → run y d i=run x (t+d) i := by
  have h : Edge (run x t) (trial x t p (!(run x t p))) p := by
    exact ⟨by simp [trial],fun i l => if_neg (by omega)⟩
  rw [run_add]
  exact h.evolve d

end Rule30.ForwardLoom.Bobbin.Relay.Rec
