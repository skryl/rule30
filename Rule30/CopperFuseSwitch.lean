import Rule30.CopperFuseAlarm

/-! All sixteen contact reassignments on separate diagnostic copies
reproduce the corresponding response through the report tick. -/
namespace Rule30.Copper.Fuse
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body)
open Flag (program cfg mark carries detected cell blank emit pad boot lead carrier data rep)
open Duo (active negative)
open Loop (Setup)
open Flag (rank span header roof pin west entry lag pos offset medium)
open Queue.Tower.Sentry.Canal
open Flag (detector tested Match captured)
variable (q : Setup) (a b : Bool)

def retarget (x : Row) (u v : Bool) : Row := fun i =>
  if i=31 then u else if i=29 then !v else x i

variable (m : 2^600∣q.w)
include m

theorem trial (u v : Bool) (i : Int) (h : -1268≤i) :
    retarget (run (start q a b) (span q)) u v i=plate q.k u v i := by
  have z := contacts q.k u v
  rw [retarget]
  split
  · subst i;exact z.1.symm
  split
  · subst i;exact z.2.symm
  rw [atRank _ _ _ _ h m,unchanged q.k a b _ (by assumption) (by assumption),
    unchanged q.k u v _ (by assumption) (by assumption)]

theorem retrigger (u v : Bool) (t : Nat) (l : t≤74) :
    detector.fires (run (retarget (run (start q a b) (span q)) u v) t) ↔
    t=74 ∧ active u v := by
  have f : detector.fires (run (retarget (run (start q a b) (span q)) u v) t) ↔
      detector.fires (run (start q u v) (span q+t)) := by
    rw [tested,tested]
    have s (i : Int) (h : -510≤i) :
        run (retarget (run (start q a b) (span q)) u v) t i=
        run (start q u v) (span q+t) i := by
      rw [launched _ _ _ m _ _ (by omega)]
      exact light_cone (fun j p _ => trial q a b m u v j (by omega))
    exact ⟨fun m i g r => (s _ g).symm.trans (m _ g r),
      fun m i g r => (s _ g).trans (m _ g r)⟩
  rw [f]
  constructor
  · intro e
    have z := (response q u v m).mp ⟨_,e⟩
    refine ⟨?_,z⟩
    by_cases h : t=74
    · exact h
    exact False.elim ((ringing q u v m z).2 _ (by unfold report;omega) e)
  rintro ⟨rfl,s⟩
  exact (ringing q u v m s).1

end Rule30.Copper.Fuse
