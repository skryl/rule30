import Rule30.CouplerStripe

/-! A constructive ordinary predecessor with a fixed alternating
right tail. The right-to-left recursion stops at the tail. -/
namespace Rule30.Coupler.Stripe
open Center.Reverse (word short)
open Center (word_bit)
set_option maxRecDepth 8192
set_option maxHeartbeats 460000
set_option Elab.async false

variable {x y z : Row} {a b i : Int} {m n t : Nat}

def back (x z : Row) (b : Int) : Nat → Bool
  | 0 => z b
  | 1 => z (b-1)
  | n+2 => localRule (x (b-↑n-1)) (back x z b (n+1)) (back x z b n)

def prev (x z : Row) (b : Int) : Row := fun i =>
  if b<i then z i else back x z b (b-i).toNat

theorem rest : Tail (prev x z b) z (b-1) := by
  intro i l
  by_cases e : b<i
  · rw [prev,if_pos e]
  rcases (show i=b ∨ i=b-1 by omega) with rfl|rfl
  · simp [prev,back]
  rw [prev,if_neg (by omega),show (b-(b-1)).toNat=1 by omega,back]

theorem invert (h : Alt z) (e : Tail x z b) : step (prev x z b)=x := by
  funext i
  by_cases l : b≤i
  · rw [e _ l]
    exact (shift h).mpr rest i (by omega)
  let k := (b-i-1).toNat
  have s : b-↑k-1=i := by unfold k;omega
  rw [step,prev,if_neg (by omega),prev,if_neg (by omega),prev,if_neg (by omega),
    show (b-(i-1)).toNat=k+2 by unfold k;omega,
    show (b-i).toNat=k+1 by unfold k;omega,
    show (b-(i+1)).toNat=k by unfold k;omega,back,s]
  simp [localRule]

def earlier (x z : Row) (b : Int) : Nat → Row
  | 0 => x
  | k+1 => earlier (prev x z b) z (b-1) k

theorem preimage (h : Alt z) (e : Tail x z b) (t : Nat) :
    run (earlier x z b t) t=x ∧ Tail (earlier x z b t) z (b-↑t) := by
  induction t generalizing x b with
  | zero => simpa [earlier,run] using e
  | succ t ih =>
    have p := ih (x:=prev x z b) (b:=b-1) rest
    rw [earlier,run,p.1,invert h e,show b-↑(t+1:Nat)=b-1-↑t by omega]
    exact ⟨rfl,p.2⟩

end Rule30.Coupler.Stripe
