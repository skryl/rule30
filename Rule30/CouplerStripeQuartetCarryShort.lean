import Rule30.CouplerStripeQuartetCarryIdentify
import Rule30.CouplerStripeQuartetCarryEffect

/-! When the high bit alone changes, a uniform bound replaces the
potentially long period. The two traces have both an equal-to-different
and a different-to-equal transition in each 24-tick window. -/
namespace Rule30.WriteChain.Quartet
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Strip.Head.Train.Compare.Order.Bridge.Bank (installed tap)

variable {x y : Row} {s n : Nat} {w : Nat → Bool} {q : Bool}

theorem short (h : installed x s n w q) (g : installed y s n w (!q)) :
    Responds (reg x (tap n) s) (reg y (tap n) s) 0 24 := by
  intro u _ v
  obtain ⟨i,a,b,e⟩ := oppositeTarget h g u (!v)
  obtain ⟨j,c,d,f⟩ := oppositeTarget h g (u+i) v
  have p : (reg x (tap n) s (u+i) ^^ reg y (tap n) s (u+i))=v := by
    unfold reg
    rw [←Nat.add_assoc]
    exact (show ∀a b : Bool,a≠(!b) → a=b by decide) _ _ e
  have m : (reg x (tap n) s (u+i+j) ^^ reg y (tap n) s (u+i+j))=(!v) := by
    unfold reg
    rw [←Nat.add_assoc]
    exact (show ∀a b : Bool,a≠b → a=(!b) by decide) _ _ f
  obtain ⟨t,l,r,k⟩ := crosses (by omega : u+i≤u+i+j) p m
  exact ⟨t,by omega,by cases v <;> simp at b d <;> omega,k⟩

theorem immediate (h : installed x s n w q) (g : installed y s n w (!q))
    (u : Nat) (l : s≤u) :
    let k : Int := ↑(tap n)
    ∃t,u≤t ∧ t<u+24 ∧ Split x y k k t t ∧
      (Retains x k (t+1) ↔ ¬Retains y k (t+1)) := by
  obtain ⟨t,a,b,e⟩ := (short h g).writes (u-s) (Nat.zero_le _)
  exact ⟨s+t,by omega,by omega,e,e.choose.1⟩

end Rule30.WriteChain.Quartet
