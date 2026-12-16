import Rule30.DoubleRelayBobbinTrackSoloFencePairPulse

/-! Optimality for this fixed station. Every one-sample predicate is input-independent for occurrence after any cutoff, and every two-sample predicate has an explicit classification. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo.Fence
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open HiddenTile.Ivy.Fifo (Word)
open ForwardLoom.Spur (heads)
open Post
set_option Elab.async false

namespace Pair
variable (s : Job)

theorem background (cut : Nat) : ∃t≥cut,∀j≤10,run (row s) (t+j) 11=flash j := by
  have a := later s cut
  have b := (stage s cut).margin
  refine ⟨(stage s cut).beginAt,by omega,fun j g=>?_⟩
  rw [(window s cut).plays _ (by omega) (by omega),Nat.add_sub_cancel_left]

theorem single (cut : Nat) (f : Bool → Prop) :
    (∃t≥cut,f (run (row s) t 11)) ↔ ∃b,f b := by
  constructor
  · rintro ⟨t,_,g⟩
    exact ⟨_,g⟩
  obtain ⟨t,h,q⟩ := background s cut
  rintro ⟨b,e⟩
  cases b
  · exact ⟨t+9,by omega,by rw [q _ (by omega)];exact e⟩
  exact ⟨t+0,by omega,by rw [q _ (by omega)];exact e⟩

namespace Pulse
open Fence.Pulse (unit)
variable (a : Post.Reader.Jobs.Job)

/-- All three other adjacent words occur arbitrarily late on
every input. Only 00 can distinguish halting on this column. -/
theorem pairs (cut : Nat) (f : Bool → Bool → Prop) :
    (∃t≥cut,f (run (seed a) t 11) (run (seed a) (t+1) 11)) ↔
      f true true ∨ f true false ∨ f false true ∨
      (Two.CM.Terminates a.1 a.2 ∧ f false false) := by
  constructor
  · rintro ⟨t,l,m⟩
    cases g : run (seed a) t 11 <;> cases h : run (seed a) (t+1) 11 <;> rw [g,h] at m
    · exact Or.inr (Or.inr (Or.inr ⟨(fixed a cut).mp ⟨t,l,g,h⟩,m⟩))
    · exact Or.inr (Or.inr (Or.inl m))
    · exact Or.inr (Or.inl m)
    exact Or.inl m
  obtain ⟨t,h,w⟩ := background (unit a 0) cut
  have q (j : Nat) (l : j<10) (e : f (flash j) (flash (j+1))) :
      ∃t≥cut,f (run (seed a) t 11) (run (seed a) (t+1) 11) := by
    exact ⟨t+j,by omega,by rw [seed,Nat.add_assoc,w _ (by omega),w _ (by omega)];exact e⟩
  rintro (m|m|m|⟨l,m⟩)
  · exact q 0 (by decide) m
  · exact q 8 (by decide) m
  · exact q 9 (by decide) m
  obtain ⟨r,u,d,g⟩ := (fixed a cut).mpr l
  exact ⟨r,u,by rw [d,g];exact m⟩

theorem minimal (cut : Nat) (f : Bool → Prop) :
    (∃t≥cut,f (run (seed a) t 11)) ↔ ∃b,f b :=
  single (unit a 0) cut f

end Pulse
end Pair

end Rule30.DoubleRelay.Bobbin.Track.Solo.Fence
