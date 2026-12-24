import Rule30.CouplerStripeSelectBankVoteTripleLiteral

/-! The deep visit receives B, A XOR NOT B, and the Toffoli
target XOR NOT A. The first two decide whether the third is data
or the next candidate marker. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Triple
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared)
attribute [local irreducible] Switch.Register.right Carrier.ray

variable {x : Row} {c a b : Bool} {s : Nat}

theorem delivered (g : Packed (right x s) (call c a b)) :
    Packed (right x (s+4096)) (slate c (!a) (!b)) := by
  rw [Switch.Register.add]
  exact leave g

theorem receive (g : Packed (right x s) (call c a b)) :
    Cells (right x (s+4096)) (target c a b ^^ !a) (a ^^ !b) b := by
  have e := delivered g
  rw [reply] at e
  exact read e

theorem through (g : Packed x (slate c a b)) :
    Loaded x true true true true := by
  intro i
  exact (east g _ (by omega)).trans (Vote.launch true true true i)

theorem launchAgain (g : Packed x (slate c a b)) : Depth.Launch x := by
  have e := launch g 0
  rw [Switch.Register.start] at e
  exact e.mpr rfl

theorem depth (g : Packed x (slate c a b)) {k : Nat} {z : Bool} (m : Depth.Gap x k z) :
    Depth.Scan x true k z := by
  have h := through g
  have p := Depth.pins true 0
  rw [Depth.epoch,Nat.mul_zero,Switch.Register.start,
    show Depth.bit true 0=true by decide] at p
  have u := east g
  exact Depth.assemble (launchAgain g) (Vote.round ⟨true,h,Or.inl rfl⟩)
    ⟨(u _ (by decide)).trans p.zero,(u _ (by decide)).trans p.one,
      (u _ (by decide)).trans p.two,(u _ (by decide)).trans p.three,
      (u _ (by decide)).trans p.four⟩ m

theorem clear (g : Packed x (slate c a b)) (i : Int) (l : -4≤i) (u : i<0) :
    x i=false := (east g i l).trans (Depth.origin true i u)

theorem route (g : Packed x (slate c (!a) (!b))) (e : b=true ∨ a=false) :
    Depth.Scan x true 3 b ∧ Depth.data x 3=(target c a b ^^ !a) := by
  have z := g
  rw [reply] at z
  obtain ⟨m,n,r⟩ := read z
  refine ⟨depth g ?_,m⟩
  refine ⟨by decide,?_,?_,by intro y;omega⟩
  · cases b
    · have q : a=false := e.resolve_left (by decide)
      rw [q] at n
      exact n
    exact r
  intro i l u
  by_cases h : -4≤i
  · exact clear g i h u
  cases b
  · rw [show i= -5 by simp [Depth.spot] at l;omega,r]
  simp [Depth.spot] at l
  omega

theorem active (g : Packed x (slate c (!a) (!b))) (e : a=true) (w : b=true) :
    Depth.Scan x true 3 true ∧ Depth.data x 3=target c true true ∧
    Depth.data (Depth.done x 3 true) 3=c := by
  subst a
  subst b
  obtain ⟨s,h⟩ := route g (Or.inl rfl)
  rw [Bool.not_true,Bool.xor_false] at h
  have l := Depth.corrected s (Depth.eastern (through g)) (Or.inr (Or.inl rfl))
  refine ⟨s,h,?_⟩
  rw [Depth.done,l,h,target]
  cases c <;> rfl

end Rule30.WriteChain.Select.Bank.Vote.Triple
