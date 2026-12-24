import Rule30.CouplerStripeQuartetPair

/-! A missing-command path of sufficient length passes through
the certified core. Read the endpoint mask by propagating one bit
back through each actual edge. -/
namespace Rule30.WriteChain.Quartet
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def Path (f : Nat → State) := ∀t,∃q,f (t+1)=nextPair (f t) q

namespace Table
variable {p : Op} {g : Table} {f : Nat → State} {a : Nat}

theorem Valid.edge (h : g.Valid p) (s : State) (q : Bool) : g.Check p s q :=
  h s.1 s.2 q

theorem Valid.left (h : g.Valid p) (e : Path f) (n : Nat) (l : n≤9)
    (m : ∀i,i<n → missing p (f (a+i+1))) : n≤g.left (f (a+n)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    have b := ih (by omega) (fun i u => m i (by omega))
    obtain ⟨q,t⟩ := e (a+n)
    have u := h.edge (f (a+n)) q
    dsimp only [Check] at u
    rw [←t] at u
    have r := u.2.1 (m n (by omega))
    rw [←Nat.add_assoc]
    omega

theorem Valid.right (h : g.Valid p) (e : Path f) (n : Nat) (l : n≤9)
    (m : ∀i,i<n → missing p (f (a+i))) : n≤g.right (f a) := by
  induction n generalizing a with
  | zero => omega
  | succ n ih =>
    have b := ih (a:=a+1) (by omega) (fun i u => by
      rw [show a+1+i=a+(i+1) by omega]
      exact m (i+1) (by omega))
    obtain ⟨q,t⟩ := e a
    have u := h.edge (f a) q
    dsimp only [Check] at u
    rw [←t] at u
    have r := u.1 (m 0 (by omega))
    omega

theorem Valid.walk (h : g.Valid p) (e : Path f) (n : Nat)
    (m : ∀i,i≤n → g.core (f (a+i))) :
    g.allows (f a) (n%6) (f (a+n)).1=true := by
  induction n generalizing a with
  | zero => exact ((h.edge (f a) false).2.2 (m 0 (by omega))).1
  | succ n ih =>
    have b := ih (a:=a+1) (fun i u => by
      rw [show a+1+i=a+(i+1) by omega]
      exact m (i+1) (by omega))
    obtain ⟨q,t⟩ := e a
    have u := h.edge (f a) q
    dsimp only [Check] at u
    rw [←t] at u
    have inc := (u.2.2 (m 0 (by omega))).2.2.2 (m 1 (by omega)) ⟨n%6,by omega⟩
    have bit := congrArg (fun w => Nat.testBit w (f (a+1+n)).1.val) inc
    dsimp only at bit
    unfold allows at b ⊢
    rw [Nat.testBit_and,b,Bool.true_and,show (n%6+1)%6=(n+1)%6 by omega] at bit
    rw [show a+(n+1)=a+1+n by omega]
    exact bit

end Table

end Rule30.WriteChain.Quartet
