import Rule30.TagRelayApexBridgeFaultRail

/-! Exact sensor perturbation of a real first-high erasure. The next command sees the original state and the same whole western continuation. -/
namespace Rule30.TagRelay.Apex
open HiddenTile.Holly.Home.Sixteen (Nibble Ready)

open HiddenTile
open HiddenTile.Holly.Home.Four (Store)
open Fir (view)
open Ruler (frame)
open Rule30.Packet (Has)
open Sixteen.Switch (Table Program)
namespace Bridge.Fault
set_option maxHeartbeats 1200000
variable {x v y : Row} {n t : Nat} {i : Nibble}

def changes : List Nat :=
  [2102,2104,2105,2115,2120,2122,2124,2126,2127,2128,2130,2131,2132,2134,2136,2137,2143,2145,2147]

theorem count : changes.length=19 ∧ changes.Nodup ∧ 2115∈changes := by decide +kernel
theorem range (h : t∈changes) : 2102≤t ∧ t≤2147 := by
  simp only [changes,List.mem_cons,List.not_mem_nil,or_false] at h
  omega

set_option maxHeartbeats 5000000 in
private theorem window (k : Fin 96) :
    Loss.missed (2066+k.val)≠Fixed.tone 5 (2066+k.val) ↔ 2066+k.val∈changes := by
  decide +revert +kernel

def attempt (x : Row) (b : Bool) (t : Nat) := if b then Loss.trial x t else run x t

theorem behavior (p : Program) (g : Ready x (drive p y) i) (b : Bool) (t : Nat)
    (u : t≤date p) :
    attempt x b t sensor≠run x t sensor ↔ i=5 ∧ b=true ∧ t∈changes := by
  have a := g
  rw [drive,Cross.issue] at a
  have z : 148≤gap p := by unfold gap;omega
  cases b
  · simp [attempt]
  rw [attempt,if_pos rfl]
  by_cases q : i=5
  · subst i
    simp only [true_and]
    by_cases d : t<2066
    · have h : t∉changes := by intro l;have := range l;omega
      simp [Loss.trial,d,h]
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt d)
    by_cases l : s<96
    · rw [Loss.observe a z (by omega),Beacon.hears a z (by omega)]
      exact window ⟨s,l⟩
    have h : 2066+s∉changes := by intro m;have := range m;omega
    rw [Loss.trial,if_neg d,Nat.add_sub_cancel_left,stable p g (by omega) u]
    simp [h]
  have w : Loss.trial x t=run x t := by
    rw [Loss.trial]
    split
    · rfl
    rw [Loss.unchanged a z q,←run_add,Nat.add_sub_of_le (by omega)]
  simp [w,q]

theorem perturbation (F : Table) (g : Ready x ((compile F).tape y) i)
    (b : Bool) (l : t≤541678) :
    attempt x b t sensor≠run x t sensor ↔ i=5 ∧ b=true ∧ t∈changes :=
  behavior (script F) (y:=y) g b t (by rwa [duration])

theorem newState (F : Table) (g : Ready x ((compile F).tape y) i) (b : Bool) :
    Ready (attempt x b 541678) y (F i) := by
  cases b
  · rw [attempt,if_neg (by decide)]
    exact Bridge.update F g
  rw [attempt,if_pos rfl,Loss.trial,if_neg (by decide),
      show 541678-2066=539612 by decide]
  exact update F g

end Bridge.Fault


end Rule30.TagRelay.Apex
