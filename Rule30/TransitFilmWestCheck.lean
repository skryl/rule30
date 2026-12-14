import Rule30.TransitFilmWest

/-!
Cuts at the incoming left fronts. Three nonhalting Queue seeds suffice
for 32 depths. Two Ring seeds suffice for 340 depths. The checker
considers every phase even if the entry time is arbitrarily late.
-/
namespace Rule30.Transit.Film
open Rotor.Front.Pair.Compass
set_option maxRecDepth 60000
set_option maxHeartbeats 10000000

namespace Binary
open Queue.Alarm (seed seed_bit)
open Drift.Binary (off)

def west : West := ⟨2497,2081,15⟩
def starts := [2497,3393,3521]

theorem ready : west.Fits seed := by
  refine ⟨(Queue.panel Queue.repeatOne).e.start,?_⟩
  intro i _
  rw [seed_bit,show west.raw=Plan.Packed.ones 4 by decide,Plan.Packed.ones_bit]
  rw [Bool.eq_iff_iff,decide_eq_true_iff,decide_eq_true_iff];omega

private theorem stable (s : Nat) (a : s ∈ starts) : Quiet seed off s ∧ west.returned 30 s := by
  simp [starts] at a
  rcases a with rfl|rfl|rfl <;>
    exact ⟨quiet _ (by decide),by unfold West.returned;decide +kernel⟩

private theorem verifiedWest : ∀ u a b : Bool, (west.stop ⟨u,a,b⟩ 5 starts).shut 30=true := by
  decide +kernel

theorem low (m : Mark) {r : Nat → Int} (p : Drift.Inside r) (h : r 0≤ -4993) :
    m.seen r off := by
  have b : west.base=2497 := rfl
  exact West.crossing p ready (verifiedWest m.later m.a m.b) stable (by omega) (by omega)

end Binary

namespace Hex
open HeadPilot (flat)
open Drift.Hex (off ribbon ribbon_bit)

def west : West := ⟨6497,469,ribbon 8⟩
def starts := [6497,6561]

theorem ready : west.Fits flat := by
  constructor
  · refine ⟨rfl,?_⟩
    intro i a
    rw [flat,decide_eq_false (by omega)]
  intro i a
  change (ribbon 8).testBit i=_
  have u : west.width=469 := rfl
  rw [ribbon_bit,flat,Bool.eq_iff_iff,decide_eq_true_iff,decide_eq_true_iff];omega

private theorem stable (s : Nat) (a : s ∈ starts) : Quiet flat off s ∧ west.returned 338 s := by
  simp [starts] at a
  rcases a with rfl|rfl <;>
    exact ⟨quiet _ (by decide),by unfold West.returned;decide +kernel⟩

private theorem verifiedWest : ∀ u a b : Bool, (west.stop ⟨u,a,b⟩ 6 starts).shut 338=true := by
  decide +kernel

theorem low (m : Mark) {r : Nat → Int} (p : Drift.Inside r) (h : r 0≤ -12993) :
    m.seen r off := by
  have b : west.base=6497 := rfl
  exact West.crossing p ready (verifiedWest m.later m.a m.b) stable (by omega) (by omega)

end Hex
end Rule30.Transit.Film
