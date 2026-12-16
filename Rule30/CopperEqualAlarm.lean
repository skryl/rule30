import Rule30.CopperEqualPast

/-! One-tick normalization at site 31 followed by a 72-tick packet.
Restoring the other tap value on a diagnostic copy prevents the
word for 269 ticks after contact. -/
namespace Rule30.Copper.Equal
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Loop (Setup)
open QueueVeto.Generated (rank ref anchor delay distance offset empty nonzero calm)
open QueueVeto.Generated (Match stamp detector captured tested)

variable (q : Setup) (b : Bool)

def report := date q+73

theorem ringing : detector.fires (run (start q false) (report q)) ∧
    ∀ t<report q, ¬detector.fires (run (start q false) t) := by
  obtain ⟨a,s⟩ := Loop.send q.k
  have r : report q=Loop.span q+72 := by unfold report;have := full q;omega
  constructor
  · apply tested.mpr
    intro i lo hi
    rw [r,launched q _ _ (by omega),captured s i lo hi]
  intro t l m
  have z := tested.mp m
  by_cases h : t≤Loop.span q
  · exact before q false t h z
  have g := z.now
  rw [show t=Loop.span q+(t-Loop.span q) by omega,hit,launched q _ _ (by omega),
    launched q _ _ (by omega)] at g
  exact (a.1 _ (by omega)).2 g

theorem forever (t : Nat) : ¬detector.fires (run (start q true) t) := by
  intro m
  have z := tested.mp m
  by_cases h : t≤Loop.span q
  · exact before q true t h z
  have r := z.now
  rw [show t=Loop.span q+(t-Loop.span q) by omega,run_add,idle,restored] at r
  exact Loop.suppress q.k 0 _ r

theorem response : detector.eventually (start q b) ↔ b=false := by
  cases b
  · exact iff_of_true ⟨_,(ringing q).1⟩ rfl
  exact iff_of_false (fun ⟨t,h⟩ => forever q t h) (by decide)

theorem vetoed (u : Nat) (l : u≤269) :
    ¬detector.fires (run (switched (readRow q false)) u) := by
  intro m
  have r := tested.mp m
  cases u with
  | zero =>
    apply before q false (date q) (by have := full q;omega)
    intro i lo hi
    have z := r _ lo hi
    rw [run,switched,if_neg (by omega)] at z
    exact z
  | succ u =>
    have a (i : Int) (hi : 0≤i) :
        run (switched (readRow q false)) (u+1) i=run (Loop.plate q.k true) u i := by
      rw [Nat.add_comm u 1,run_add]
      exact light_cone (fun j h _ => vetoPlate q j (by omega))
    have f := r.now
    change hit (run (switched (readRow q false)) (u+1)) 0 at f
    rw [hit,a _ (by decide),a _ (by decide)] at f
    exact Loop.quiet q.k 0 _ f

end Rule30.Copper.Equal
