import Rule30.CouplerStripeQuartetCarryRead

/-! One period of the target, or of its net changes, determines
the entire installed word including the source result. The sampling
starts at the same relative tick for the two encodings. -/
namespace Rule30.WriteChain.Quartet
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Strip.Head.Train.Compare.Order.Bridge.Bank (installed tap span)
variable {x y : Row} {s t n : Nat} {w v : Nat → Bool} {q b : Bool}

def delta (f : Stream) (i : Nat) := f i ^^ f (i+1)

theorem identify (h : installed x s n w q) (g : installed y t n v b)
    (a : Nat) (l : setupTime (span n)≤a)
    (e : ∀i,a≤i → i<a+2*span n → reg x (tap n) s i=reg y (tap n) t i) :
    Same n w v q b := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨i,u,r,z,_⟩ := separateInputs h g bad a l true
  rw [e i u r,Bool.xor_self] at z
  contradiction

theorem identifyDelta (h : installed x s n w q) (g : installed y t n v b)
    (a : Nat) (l : setupTime (span n)≤a)
    (e : ∀i,a≤i → i<a+2*span n →
      delta (reg x (tap n) s) i=delta (reg y (tap n) t) i) :
    Same n w v q b := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨i,u,r,z,c⟩ := separateInputs h g bad a l false
  have m := e i u r
  unfold delta at m
  exact (show ∀a b c d : Bool,(a ^^ b)=false → (c ^^ d)=true →
    (a ^^ c)=(b ^^ d) → False by decide) _ _ _ _ z c m

theorem oppositeTarget (h : installed x s n w q) (g : installed y s n w (!q))
    (u : Nat) (z : Bool) : ∃i,0<i ∧ i≤(if z then 14 else 10) ∧
      (target x (tap n) (s+u+i) ^^ target y (tap n) (s+u+i))≠z := by
  have e := (installedEngine h).source.later (t:=s+u) (by omega)
  have f := (installedEngine g).source.later (t:=s+u) (by omega)
  apply e.switches f _ z
  intro i
  have a := Strip.Head.Train.Compare.Order.Bridge.Bank.persist h g (u+i)
  unfold Strip.Head.Train.Compare.Order.Bridge.Bank.get at a
  rw [←Nat.add_assoc] at a
  exact (show ∀a b q : Bool,(a ^^ b)=(q ^^ !q) → b=(!a) by decide) _ _ _ a

end Rule30.WriteChain.Quartet
