import Rule30.CouplerStripeRiseOffsetTrace

/-! A translation-invariant alarm triggered by any finite raw
space-time box cannot distinguish any two inputs that retain
unbounded far access. Tests can depend on the moving coordinate
and phase. The occurrence may have any width or duration. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Rise.Offset
open Switch.Register (right Shared)
open Switch.Register (Cycle)
open Depth (spot slot)
attribute [local irreducible] Switch.Register.right
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def Box (x : Row) (t : Nat) (j : Int) (h w : Nat) (d : Fin h) (i : Fin w) :=
  Rule30.run x (t+d.val) (j+↑i.val)

def Test := Int → Nat → (h w : Nat) → (Fin h → Fin w → Bool) → Prop

def Fired (A : Test) (x : Row) :=
  ∃(t : Nat) (j : Int) (h w : Nat),A (j-↑t) (t%131072) h w (Box x t j h w)

variable {x y : Row} {A : Test}

theorem box (e : Covers x y) (t : Nat) (j : Int) (h : Nat) :
    ∃a b : Nat,0<b ∧ ∀n w : Nat,
      Box x t j h w=Box y (tick (a+b*n)+t) (j+↑(tick (a+b*n))) h w := by
  obtain ⟨a,b,l,g⟩ := e (j-↑t-↑h)
  refine ⟨a,b,l,?_⟩
  intro n w
  funext d i
  have u := d.isLt
  rw [Box,Box,Nat.add_assoc,show j+↑(tick (a+b*n))+↑i.val=j+↑i.val+↑(tick (a+b*n)) by omega]
  exact physical (g n) _ _ (by omega)

theorem repeatAlarm (e : Covers x y) (f : Fired A x) :
    ∃(t : Nat) (j : Int) (h w a b : Nat),0<b ∧ ∀n : Nat,
      let u := tick (a+b*n)+t
      let i := j+↑(tick (a+b*n))
      A (i-↑u) (u%131072) h w (Box y u i h w) := by
  obtain ⟨t,j,h,w,z⟩ := f
  obtain ⟨a,b,l,g⟩ := box e t j h
  refine ⟨t,j,h,w,a,b,l,?_⟩
  intro n
  dsimp only
  rw [←g n w,show j+↑(tick (a+b*n))-↑(tick (a+b*n)+t:Nat)=j-↑t by omega,
    show (tick (a+b*n)+t)%131072=t%131072 from Nat.mul_add_mod_self_left 131072 _ _]
  exact z

theorem implies (e : Covers x y) (f : Fired A x) : Fired A y := by
  obtain ⟨t,j,h,w,a,b,_,g⟩ := repeatAlarm e f
  exact ⟨_,_,h,w,g 0⟩

theorem sameAlarms (p : Pivot.Enabled x) (q : Pivot.Enabled y)
    (h : Wide x) (g : Wide y) (A : Test) : Fired A x ↔ Fired A y :=
  ⟨implies (covers p q h g),implies (covers q p g h)⟩

theorem separation (p : Pivot.Enabled x) (q : Pivot.Enabled y)
    (f : Fired A x) (d : ¬Fired A y) (g : Wide y) : ¬Wide x :=
  fun h => d ((sameAlarms p q h g A).mp f)

end Rule30.WriteChain.Select.Bank.Vote.Rise.Offset
