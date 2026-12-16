import Rule30.CopperFlagPast

/-! The same 527-bit pattern fires on the active branch and is absent
forever on the other. Reversing just the tap exchanges the responses. -/
namespace Rule30.Copper.Flag
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body)
open Queue.Tower.Sentry.Canal
open Loop (Setup translated evolve)
open Watched.Control.Motion.Vault (Ray.walk)
variable (q : Setup) (b : Bool)

def report := span q+72

theorem ringing : detector.fires (run (start q false) (report q)) ∧
    ∀ t<report q, ¬detector.fires (run (start q false) t) := by
  obtain ⟨u,s⟩ := goes q.k
  constructor
  · apply tested.mpr
    intro i lo hi
    rw [report,launched q false _ _ (by omega),captured s i lo hi]
  intro t l m
  have z := tested.mp m
  by_cases h : t≤span q
  · exact before q false t h z
  have r := z.now
  unfold report at l
  rw [show t=span q+(t-span q) by omega,hit,launched q false _ _ (by omega),
    launched q false _ _ (by omega)] at r
  exact (u.1 _ (by omega)).2 r

theorem forever (t : Nat) : ¬detector.fires (run (start q true) t) := by
  intro m
  have z := tested.mp m
  by_cases h : t≤span q
  · exact before q true t h z
  have r := z.now
  rw [show t=span q+(t-span q) by omega,run_add,idle,restored] at r
  exact stays q.k 0 _ r

theorem response : detector.eventually (start q b) ↔ b=false := by
  cases b
  · exact iff_of_true ⟨_,(ringing q).1⟩ rfl
  exact iff_of_false (fun ⟨t,h⟩ => forever q t h) (by decide)

def switched (x : Row) : Row := fun i => if i=31 then !(x i) else x i
def trial := switched (run (start q b) (span q))

theorem contactFlip (i : Int) (l : -668≤i) : trial q b i=plate q.k (!b) i := by
  rw [trial,switched,atRank q b i l]
  split
  · subst i;rw [contact,contact]
  rename_i h
  rw [same _ b _ h,same _ (!b) _ h]

theorem retrigger (t : Nat) (l : t≤72) :
    detector.fires (run (trial q b) t) ↔ t=72 ∧ b=true := by
  have f : detector.fires (run (trial q b) t) ↔
      detector.fires (run (start q (!b)) (span q+t)) := by
    rw [tested,tested]
    have s (i : Int) (h : -510≤i) :
        run (trial q b) t i=run (start q (!b)) (span q+t) i := by
      rw [launched _ _ _ _ (by omega)]
      exact light_cone (fun j p _ => contactFlip q b j (by omega))
    exact ⟨fun m i g r => (s _ g).symm.trans (m _ g r),
      fun m i g r => (s _ g).trans (m _ g r)⟩
  rw [f]
  cases b
  · exact iff_of_false (forever _ _) (by simp)
  constructor
  · intro h
    refine ⟨?_,rfl⟩
    by_cases g : t=72
    · exact g
    exact False.elim ((ringing q).2 _ (by unfold report;omega) h)
  rintro ⟨rfl,_⟩
  exact (ringing q).1

end Rule30.Copper.Flag
