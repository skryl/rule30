import Rule30.CouplerStripeRiseOffsetChain
import Rule30.CouplerStripeRiseOffsetBarrier

/-! The original seed and every far-clock advance keep unbounded
access. No other fixed offset on an allowed input supports the
doubling schedule. On the original schedule, a single added high
eventually fixes every finite part of the downstream circuit. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Rise.Offset
open Switch.Register (right Shared)
open Switch.Register (Cycle)
open Depth (spot slot)
attribute [local irreducible] Switch.Register.right
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable {x : Row} {n a b : Nat}

theorem seedWide : Wide (Depth.base true) := by
  apply (wide Pivot.original).mpr
  intro r
  exact ⟨0,by simp [frame,tick,Shared]⟩

theorem advanced (n : Nat) : Wide (frame (Depth.base true) n) :=
  (wide (shifted Pivot.original n)).mpr (fun _ => ⟨n,fun _ _ => rfl⟩)

theorem onePhase (p : Pivot.Enabled x) (a b : Nat) :
    (∃f,Deep x a b f) ↔ (∀f,Deep x a b f) ∧ a≤b ∧ x=frame (Depth.base true) (b-a) := by
  constructor
  · rintro ⟨_,h⟩
    have e := (classified p).mp h
    exact ⟨fun _ => (classified p).mpr e,e⟩
  exact fun h => ⟨fun _ => 0,h.1 _⟩

theorem lock (p : Pivot.Enabled x) (d : x≠Depth.base true) :
    ∃k a,8≤k ∧ First x (spot k a) ∧
    ∀n : Nat,∃M : Nat,∀m v : Nat,M≤m →
      let s := tick (unit m v)
      Flow.Link x s k true a ∧
      Flow.output x 31 (slot k) (Flow.begin s k a) 0=(!Depth.data x k) ∧
      ∀j : Nat,j≤n → Copies x (slot k) s (Depth.finish k a) j := by
  obtain ⟨r,h,e⟩ := initial p d
  obtain ⟨k,a,l,_,w⟩ := pinned (m:=(-r).toNat) p e (by omega) 0
  rw [←w] at h
  refine ⟨k,a,l,h,?_⟩
  intro n
  refine ⟨2*k+2+n,?_⟩
  intro m v u
  exact replay p h n (by unfold Flow.site slot;omega) v

theorem distinction {A : Test} (p : Pivot.Enabled x) (d : ¬Fired A (Depth.base true))
    (h : Fired A x) : ∃r : Int,∀s i,Track.Clock x s → Visit x s i → r≤i :=
  blocked p Pivot.original h d seedWide

theorem noTest {ι : Type} (enc : ι → Row) (p : ∀i,Pivot.Enabled (enc i))
    (h : ∀i,Wide (enc i)) (H : ι → Prop) (yes : ∃i,H i) (no : ∃i,¬H i) :
    ¬∃A : Test,∀i,Fired A (enc i) ↔ H i := by
  rintro ⟨A,z⟩
  obtain ⟨i,u⟩ := yes
  obtain ⟨j,v⟩ := no
  exact v ((z j).mp ((sameAlarms (p i) (p j) (h i) (h j) A).mp ((z i).mpr u)))

end Rule30.WriteChain.Select.Bank.Vote.Rise.Offset
