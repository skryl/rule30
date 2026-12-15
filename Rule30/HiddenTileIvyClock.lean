import Rule30.HiddenTileIvyChanges

/-! At the observer's site every comparison between two turns
reduces to three sample positions, even across a single veto. -/
namespace Rule30.HiddenTile.Ivy
open Willow (Slot)
open Twig (Map Strike state)

variable {r s : Nat → Row} {x : Row} {m : Map} {b : Nat → Slot}
  {i : Slot} {k d j : Nat}

theorem Uniform.clock (g : Uniform r m b) (a : ∀t,r t probe=s t 0) : Clock s b := by
  intro q k t l
  obtain ⟨v,h,e⟩ := g q
  obtain ⟨w,u,f⟩ := g k
  rw [←a,←a,e t l,f t l]
  exact h.diff u l

theorem Ready.clock (g : Ready x (constant m) i) :
    Clock (run x) (state (constant m) 0 i) :=
  (Aligned.uniform g).clock (trace x)

theorem Ready.editedClock (g : Ready x (constant m) i) (a : occupied x k) (v : Strike d j) :
    Clock (veto x k d j) (updated (constant m) 0 i k) :=
  (Aligned.filtered g (k:=k) a v).clock (editedTrace x k d j)

def broken (r : Nat → Row) (t : Nat) := r (t+period) 0≠r t 0

theorem Clock.broken (g : Clock r b) (t : Nat) :
    Ivy.broken r t ↔ differs (b (t/period+1)) (b (t/period)) (t%period) := by
  have e := g (t/period+1) (t/period) (t%period) (Nat.mod_lt _ (by decide))
  have d := Nat.div_add_mod t period
  rw [Nat.mul_add,Nat.mul_one,show period*(t/period)+period+t%period=t+period by omega,d] at e
  exact e

end Rule30.HiddenTile.Ivy
