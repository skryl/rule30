import Rule30.CouplerStripeSelectBankVoteTrackClock

/-! Every earlier clock sees a marker at or
shallower than the current record. The same bound survives
all the initial changes supported by the two-output test. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Track
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared)
attribute [local irreducible] Switch.Register.right Carrier.ray

variable {x : Row} {m n j k t r : Nat} {a b : Bool}

theorem monotone (l : j≤m) (h : Rise.At j r b) (g : Rise.At m k a) :
    Depth.spot k a≤Depth.spot r b := by
  induction l generalizing k a with
  | refl =>
    obtain ⟨rfl,rfl⟩ := Rise.unique h g
    exact Int.le_refl _
  | @step i _ ih =>
    obtain ⟨w,d,u⟩ := Rise.existsAt i
    exact Int.le_trans (Int.le_of_lt (Rise.earlier u g)) (ih u)

theorem odd (h : Rise.At m k a) (n : Nat) :
    right (Depth.base true) (Rise.pulse m*(2*n+1)) (Depth.spot k a)=true := by
  have c := (Depth.prefixCycle h.2).double
  rw [Nat.mul_succ,←Nat.mul_assoc,Switch.Register.add]
  exact ((c.times n).after (Rise.pulse m) _ (Int.le_refl _)).trans h.2.mark

theorem lower (h : Rise.At m k a) (p : Rise.Patch x k n)
    (c : Clock x t) (l : t<Rise.pulse (m+1)) :
    ∃i : Int,Depth.spot k a≤i ∧ i<0 ∧ right x t i=true := by
  obtain ⟨j,r,e⟩ := classify (Rise.input h.1 p) c
  have u : Rise.pulse j≤t := by
    rw [e]
    have z := Nat.mul_le_mul_left (Rise.pulse j) (show 1≤2*r+1 by omega)
    rwa [Nat.mul_one] at z
  have v : j≤m := by
    by_cases b : j≤m
    · exact b
    have z := Nat.pow_le_pow_right (by decide : 0<2) (show m+1≤j by omega)
    have f : Rise.pulse (m+1)≤Rise.pulse j := by
      rw [pulseEq,pulseEq,index,index]
      omega
    omega
  obtain ⟨w,d,g⟩ := Rise.existsAt j
  have z := monotone v g h
  have y := Depth.nearSpot k a
  have q := Depth.nearSpot w d
  have l := g.1
  exact ⟨_,z,by omega,by rw [e,(Flow.outside p).after _ _ (by unfold Depth.slot;omega),odd g]⟩

theorem bounded (h : Rise.At m k a) (p : Rise.Patch x k n)
    (c : Clock x t) (l : t<Rise.pulse (m+1)) (f : Depth.Gap (right x t) r b) :
    Depth.spot k a≤Depth.spot r b := by
  obtain ⟨i,u,v,w⟩ := lower h p c l
  by_cases y : Depth.spot k a≤Depth.spot r b
  · exact y
  rw [f.clear _ (by omega) v] at w
  contradiction

end Rule30.WriteChain.Select.Bank.Vote.Track
