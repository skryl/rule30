import Rule30.CopperGuardCompactLayout

/-!
A single earlier point on the existing receiver chain. It can be
used as the origin for the same fixed two-cell test. The point
is chosen from the contact geometry alone.
-/
namespace Rule30.Copper.GuardCompact
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Watched.Control (Pair push)

open Repetition (Failed Broken)

def links (T : Nat) := bound T+1
def site (d : Int) (T : Nat) := d-41*↑(links T)
def due (T : Nat) := T+(72+129*links T)

variable {x : Row} {T : Nat} {d : Int}

theorem prepared (h : Lower (run x T) d 4) :
    Before x (site d T) T (4+links T) :=
  clean h (Nat.lt_succ_self _)

theorem distance (T : Nat) :
    17*(41*links T)≤164*T+11849 ∧ 17*due T≤533*T+38505 := by
  unfold due links bound;omega

theorem heard (h : Coupler.Panel (run x T) d) (a : run x T (d+31)=false) :
    First x (site d T) (due T) ∧ Broken (run x) (site d T) (due T+1) :=
  Copper.announce h (prepared h.1) a

theorem never (h : Coupler.Panel (run x T) d) (a : run x T (d+31)=true) (t : Nat) :
    ¬hit (run x t) (site d T) := by
  by_cases e : t<T
  · obtain ⟨_,_,_,g⟩ := prepared h.1
    exact g t e
  rw [show t=T+(t-T) by omega,run_add]
  exact (h.block a).1 _ _

theorem detects (h : Coupler.Panel (run x T) d) :
    Failed (run x) (site d T) ↔ run x T (d+31)=false :=
  Copper.inTime h (prepared h.1)

theorem west (h : Lower (run x T) d 4) (t : Nat) (l : t≤T) (i : Int)
    (a : i≤site d T) :
    run x t i=ground (4+links T-cost (T-t)) (site d T-i).toNat := by
  have u : cost (T-t)<links T := Nat.lt_succ_of_le (range _ _ (by omega))
  have g := Coupler.downstream (early h t l) (links T-cost (T-t))
  have f : d-41*↑(cost (T-t))-41*↑(links T-cost (T-t):Nat)=site d T := by
    unfold site;omega
  rw [f,←Nat.add_sub_assoc (Nat.le_of_lt u)] at g
  have z := g (site d T-i).toNat
  rwa [show site d T-↑(site d T-i).toNat=i by omega] at z

end Rule30.Copper.GuardCompact
