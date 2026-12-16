import Rule30.CouplerBadgeVeto

/-! Exact cost of inferring a clock phase from one stationary
column after wake. The endpoint of the comparison is included. -/
namespace Rule30.Coupler.Phase
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass hiding bit east
open Queue.Fast (Clock)
open Ruler (frame)
open QueueVeto.Stride (density oddPart)
set_option maxHeartbeats 340000
set_option maxRecDepth 5200
set_option Elab.async false
open Queue.Flare.Mill (slide slideRun)
open Chorus (Wake)
open Queue.Flare.Focus (train rawOrigin age aged agedLoaded)
open Queue.Fast (raw)
open Queue.Flare (Base bit)
open QueueVeto.FuseLine (live)
open DoubleRelay.Bobbin
open Return (prog)
open Current (epoch)
open Badge (yard setup code boot panel endAt tip)
open Chorus (testAt speed scar)

variable (c : Clock)

def samples (t i : Nat) := run (c.row t) i c.d

def Same (t v n : Nat) := ∀i<n,samples c t i=samples c v i

theorem band (t v n : Nat) :
    Same c t v n ↔ ∀i>c.d-↑n,c.row t i=c.row v i := by
  constructor
  · intro e i l
    apply Classical.byContradiction
    intro d
    have upper (j : Int) (h : c.d<j) : c.row t j=c.row v j := by
      rw [c.fixed _ j (by omega),c.fixed _ j (by omega)]
    obtain ⟨k,r,b⟩ := exists_rightmost (fun g => d (congrFun g i)) upper
    have z : k≤c.d := Int.le_of_not_gt (fun g => r (upper _ g))
    have y : i≤k := Int.le_of_not_gt (fun g => d (b _ g))
    have q := (Rightmost.after ⟨r,b⟩ (c.d-k).toNat).1
    rw [show k+↑(c.d-k).toNat=c.d by omega] at q
    exact q (e _ (by omega))
  intro e i l
  exact light_cone (fun j a _ => e _ (by omega))

theorem exactWidth (t v k : Nat) :
    Same c t v (c.distance k) ↔ t%2^k=v%2^k := by
  rw [band,←c.residue,c.band]
  constructor
  · exact fun h i l _ => h i l
  intro h i a
  by_cases l : i≤c.d
  · exact h _ a l
  rw [c.fixed _ i (by omega),c.fixed _ i (by omega)]

theorem first (t k : Nat) :
    Same c (t+2^k) t (c.distance k) ∧
      samples c (t+2^k) (c.distance k)≠samples c t (c.distance k) := by
  have z := c.front t k
  have y := (z.after (c.distance k)).1
  rw [Clock.tap,Int.sub_add_cancel] at y
  exact ⟨(band ..).mpr z.2,y⟩

theorem sharp (t v k : Nat) :
    Same c t v (c.distance k+1) ↔ t%2^(k+1)=v%2^(k+1) := by
  constructor
  · intro h
    have y := (band ..).mp h
    apply (exactWidth ..).mp
    apply (band ..).mpr
    intro i l
    apply Classical.byContradiction
    intro q
    obtain ⟨j,r,b⟩ := exists_rightmost (fun g => q (congrFun g i)) y
    have z : i≤j := Int.le_of_not_gt (fun w => q (b _ w))
    obtain ⟨m,e⟩ := Badge.changes c t v ⟨r,b⟩
    by_cases p : k<m
    · by_cases g : k+1=m
      · rw [←g,Clock.tap] at e;omega
      have v := c.decreasing (show k+1<m by omega)
      unfold Clock.tap at *
      omega
    have a : c.tap k≤c.tap m := by
      by_cases h : k=m
      · rw [h];omega
      exact Int.le_of_lt (c.decreasing (by omega))
    exact r (y _ (by unfold Clock.tap at *;omega))
  intro h
  have q := (exactWidth c t v (k+1)).mpr h
  have e := c.decrease k
  unfold Clock.tap at e
  exact fun i l => q i (by omega)

end Rule30.Coupler.Phase
