import Rule30.CopperGuardCompact

/-!
Explicit inverse synchronization checkpoints. Only the two
incoming eastern booleans are quantified in each finite check.
-/
namespace Rule30.Copper.GuardCompact
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Watched.Control (Pair push)

set_option maxRecDepth 8192

theorem reset1 : Resets 29 0 8 := by unfold Resets;decide +kernel
theorem reset2 : Resets 28 8 35 := by unfold Resets;decide +kernel
theorem reset3 : Resets 27 35 40 := by unfold Resets;decide +kernel
theorem reset4 : Resets 26 40 47 := by unfold Resets;decide +kernel
theorem reset5 : Resets 25 47 60 := by unfold Resets;decide +kernel
theorem reset6 : Resets 24 60 70 := by unfold Resets;decide +kernel
theorem reset7 : Resets 23 70 75 := by unfold Resets;decide +kernel
theorem reset8 : Resets 22 75 86 := by unfold Resets;decide +kernel
theorem reset9 : Resets 21 86 91 := by unfold Resets;decide +kernel
theorem reset10 : Resets 20 91 108 := by unfold Resets;decide +kernel
theorem reset11 : Resets 19 108 114 := by unfold Resets;decide +kernel
theorem reset12 : Resets 18 114 119 := by unfold Resets;decide +kernel
theorem reset13 : Resets 17 119 126 := by unfold Resets;decide +kernel
theorem reset14 : Resets 16 126 132 := by unfold Resets;decide +kernel
theorem reset15 : Resets 15 132 141 := by unfold Resets;decide +kernel
theorem reset16 : Resets 14 141 149 := by unfold Resets;decide +kernel
theorem reset17 : Resets 13 149 164 := by unfold Resets;decide +kernel

theorem cycle {x : Row} {d : Int} (h : Lower (run x 17) d 4) : Lower x (d-164) 4 := by
  have h0 : Strip (run x 17) d 30 0 := fun i _ => h.phase (u:=30) (by decide) i
  have h1 := slip x d 16 (by decide : 0≤8) reset1 h0
  have h2 := slip x d 15 (by decide : 8≤35) reset2 h1
  have h3 := slip x d 14 (by decide : 35≤40) reset3 h2
  have h4 := slip x d 13 (by decide : 40≤47) reset4 h3
  have h5 := slip x d 12 (by decide : 47≤60) reset5 h4
  have h6 := slip x d 11 (by decide : 60≤70) reset6 h5
  have h7 := slip x d 10 (by decide : 70≤75) reset7 h6
  have h8 := slip x d 9 (by decide : 75≤86) reset8 h7
  have h9 := slip x d 8 (by decide : 86≤91) reset9 h8
  have h10 := slip x d 7 (by decide : 91≤108) reset10 h9
  have h11 := slip x d 6 (by decide : 108≤114) reset11 h10
  have h12 := slip x d 5 (by decide : 114≤119) reset12 h11
  have h13 := slip x d 4 (by decide : 119≤126) reset13 h12
  have h14 := slip x d 3 (by decide : 126≤132) reset14 h13
  have h15 := slip x d 2 (by decide : 132≤141) reset15 h14
  have h16 := slip x d 1 (by decide : 141≤149) reset16 h15
  have h17 := slip x d 0 (by decide : 149≤164) reset17 h16
  intro i
  have f := h17 (i+41+41+41+41) (by omega)
  rw [ground,skew,skew,skew,skew] at f
  rw [show d-164-↑i=d-↑(i+41+41+41+41:Nat) by omega]
  exact f

end Rule30.Copper.GuardCompact
