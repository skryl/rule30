import Rule30.QueueVetoGeneratedPast

/-! Autonomous arrival and all-time silence. A separate diagnostic
restoring the generated tap suppresses the entire response window. -/
namespace Rule30.QueueVeto.Generated
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)

variable (k : Nat) (b : Bool)

def report := date k+72

theorem ringing : detector.fires (run (start k false) (report k)) ∧
    ∀ t<report k, ¬detector.fires (run (start k false) t) := by
  obtain ⟨a,s⟩ := (panel k false).fire (polarity k false)
  constructor
  · apply tested.mpr
    intro i lo hi
    rw [report,launched k false _ _ (by omega),captured s i lo hi]
  intro t l m
  have z := tested.mp m
  by_cases h : t≤date k
  · exact before k false t h z
  have r := z.now
  unfold report at l
  rw [show t=date k+(t-date k) by omega,hit,launched k false _ _ (by omega),
    launched k false _ _ (by omega)] at r
  exact (a.1 _ (by omega)).2 r

theorem forever (t : Nat) : ¬detector.fires (run (start k true) t) := by
  intro m
  have z := tested.mp m
  by_cases h : t≤date k
  · exact before k true t h z
  have r := z.now
  rw [show t=date k+(t-date k) by omega,run_add,idle,restored] at r
  exact ((panel k true).block (polarity k true)).1 0 _ r

theorem response : detector.eventually (start k b) ↔ b=false := by
  cases b
  · exact iff_of_true ⟨_,(ringing k).1⟩ rfl
  exact iff_of_false (fun ⟨t,h⟩ => forever k t h) (by decide)

def veto (x : Row) : Row := fun j => if j=31 then true else x j

theorem vetoed (u : Nat) (l : u≤268) :
    ¬detector.fires (run (veto (run (start k false) (date k))) u) := by
  intro m
  have a (i : Int) (hi : 0≤i) :
      run (veto (run (start k false) (date k))) u i=run (plate k true) u i := by
    apply light_cone
    intro j q _
    rw [veto]
    split
    · subst j
      exact (polarity k true).symm
    rw [atRank k false j (by omega),samePlate k j (by assumption)]
  have r := (tested.mp m).now
  rw [hit,a _ (by decide),a _ (by decide)] at r
  exact ((panel k true).block (polarity k true)).1 0 _ r

end Rule30.QueueVeto.Generated
