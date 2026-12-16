import Rule30.CopperFusePast

/-! On ordinary runs the NAND result is a raw bit two ticks after contact.
Changing that wire alone in a diagnostic quiet copy forces the alarm. -/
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
def report := span q+74

variable (m : 2^600∣q.w)
include m

theorem wire : run (start q a b) (span q+2) 29=(!(a && b)) := by
  rw [launched q a b m _ _ (by decide)]
  exact (ready q.k a b).compute.2

theorem ringing (e : active a b) : detector.fires (run (start q a b) (report q)) ∧
    ∀t<report q, ¬detector.fires (run (start q a b) t) := by
  obtain ⟨u,s⟩ := signal q.k a b e
  constructor
  · apply tested.mpr
    intro i lo hi
    rw [report,launched q a b m _ _ (by omega),captured s i lo hi]
  intro t l g
  have z := tested.mp g
  by_cases h : t≤span q
  · exact before q a b m t h z
  have r := z.now
  unfold report at l
  rw [show t=span q+(t-span q) by omega,hit,launched q a b m _ _ (by omega),
    launched q a b m _ _ (by omega)] at r
  exact (u.1 _ (by omega)).2 r

theorem forever (t : Nat) : ¬detector.fires (run (start q true true) t) := by
  intro g
  have z := tested.mp g
  by_cases h : t≤span q
  · exact before q true true m t h z
  have r := z.now
  rw [show t=span q+(t-span q) by omega,run_add,idle q m,restored] at r
  exact shut q.k 0 _ r

theorem response : detector.eventually (start q a b) ↔ active a b := by
  by_cases h : active a b
  · exact iff_of_true ⟨_,(ringing _ _ _ m h).1⟩ h
  obtain ⟨rfl,rfl⟩ := negative h
  exact iff_of_false (fun ⟨t,g⟩ => forever q m t g) h

def forceHigh (x : Row) : Row := fun i => if i=29 then true else x i

theorem ignition :
    let x := run (start q true true) (span q+2)
    x 29=false ∧ detector.fires (run (forceHigh x) 72) ∧
      ∀t<72, ¬detector.fires (run (forceHigh x) t) := by
  dsimp only
  rw [wire q _ _ m,run_add,idle q m,restored]
  let x := run (plate q.k true true) 2
  have h : Coupler.Nand.Wire x 0 := (ready q.k true true).compute.1
  obtain ⟨u,v⟩ := h.force (y:=forceHigh x) (fun i l => by rw [forceHigh,if_neg (by omega)])
    (by simp [forceHigh]) 0
  exact ⟨rfl,tested.mpr (captured v),fun t l g => u.2 t l (tested.mp g).now⟩

end Rule30.Copper.Fuse
