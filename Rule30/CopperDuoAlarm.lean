import Rule30.CopperDuoPast

/-! The fixed receiver realizes NAND at the common date. Changing
either or both contacts on a diagnostic copy gives the same truth
table over the entire 72-tick response window. -/
namespace Rule30.Copper.Duo
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Loop (Setup)
open Queue.Tower.Sentry.Canal
open QueueVeto.Generated (rank ref anchor delay distance offset empty nonzero calm)
open QueueVeto.Generated (Match stamp detector captured tested)
open Equal (pin roof west position topPosition strict)

variable (q : Setup) (a b : Bool)

def report := Loop.span q+72

theorem ringing (e : active a b) : detector.fires (run (start q a b) (report q)) ∧
    ∀ t<report q, ¬detector.fires (run (start q a b) t) := by
  obtain ⟨u,s⟩ := blast (ready q.k a b) e
  constructor
  · apply tested.mpr
    intro i lo hi
    rw [report,launched q a b _ _ (by omega),captured s i lo hi]
  intro t l m
  have z := tested.mp m
  by_cases h : t≤Loop.span q
  · exact before q a b t h z
  have r := z.now
  unfold report at l
  rw [show t=Loop.span q+(t-Loop.span q) by omega,hit,launched q a b _ _ (by omega),
    launched q a b _ _ (by omega)] at r
  exact (u.1 _ (by omega)).2 r

theorem forever (t : Nat) : ¬detector.fires (run (start q true true) t) := by
  intro m
  have z := tested.mp m
  by_cases h : t≤Loop.span q
  · exact before q true true t h z
  have r := z.now
  rw [show t=Loop.span q+(t-Loop.span q) by omega,run_add,idle,restored] at r
  exact shut (ready q.k true true) 0 _ r


theorem response : detector.eventually (start q a b) ↔ active a b := by
  by_cases e : active a b
  · exact iff_of_true ⟨_,(ringing q a b e).1⟩ e
  have v : a=true ∧ b=true := by cases a <;> cases b <;> simp_all [active]
  apply iff_of_false _ e
  rw [v.1,v.2]
  exact fun ⟨t,h⟩ => forever q t h

def retarget (x : Row) (u v : Bool) : Row := fun i =>
  if i=31 then u else if i=29 then !v else x i

theorem trial (u v : Bool) (i : Int) (h : -268≤i) :
    retarget (run (start q a b) (Loop.span q)) u v i=plate q.k u v i := by
  have z := contacts (ready q.k u v)
  rw [retarget]
  split
  · subst i;exact z.1.symm
  split
  · subst i;exact z.2.symm
  rw [atRank _ _ _ _ h,unchanged q.k a b _ (by assumption) (by assumption),
    unchanged q.k u v _ (by assumption) (by assumption)]

theorem retrigger (u v : Bool) (t : Nat) (l : t≤72) :
    detector.fires (run (retarget (run (start q a b) (Loop.span q)) u v) t) ↔
    t=72 ∧ active u v := by
  have f : detector.fires (run (retarget (run (start q a b) (Loop.span q)) u v) t) ↔
      detector.fires (run (start q u v) (Loop.span q+t)) := by
    rw [tested,tested]
    have s (i : Int) (h : -170≤i) :
        run (retarget (run (start q a b) (Loop.span q)) u v) t i=
        run (start q u v) (Loop.span q+t) i := by
      rw [launched _ _ _ _ _ (by omega)]
      exact light_cone (fun j p _ => trial q a b u v j (by omega))
    exact ⟨fun m i g r => (s _ g).symm.trans (m _ g r),
      fun m i g r => (s _ g).trans (m _ g r)⟩
  rw [f]
  constructor
  · intro e
    have z := (response q u v).mp ⟨_,e⟩
    refine ⟨?_,z⟩
    by_cases h : t=72
    · exact h
    exact False.elim ((ringing q u v z).2 _ (by unfold report;omega) e)
  rintro ⟨rfl,m⟩
  exact (ringing q u v m).1

end Rule30.Copper.Duo
