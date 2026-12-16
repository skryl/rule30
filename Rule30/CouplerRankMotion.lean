import Rule30.CouplerRankNear
import Rule30.CopperFuseCarrier

/-! Translate a physical clock, or start it at a later row, without
changing any spacing between its taps. This section uses the moving
rightmost discrepancies directly. -/
namespace Rule30.Coupler.Rank
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Queue.Binary (parse age body bits capacity)
open Pulse (Word)
open Ruler (frame)
open Copper.GuardMeet (transfer)
open Copper
open Loop (translated move)

variable (c : Clock) (s : Nat)

private theorem shiftChange (j : Nat) :
    Rightmost (frame (translated c.x s) (c.P*2^j)) (translated c.x s) (c.tap j-↑s) := by
  have r := c.change j
  constructor
  · rw [move,translated,Int.sub_add_cancel]
    exact r.1
  intro i l
  rw [move,translated]
  exact r.2 _ (by omega)

def translate : Clock where
  x := translated c.x s
  d := c.d-↑s
  P := c.P
  E := c.E
  B := c.distance
  H i l := by
    rw [move,translated,c.H _ (by omega)]
  L j := by
    rw [show c.d-↑s-↑(c.distance j)=c.tap j-↑s by unfold Clock.tap;omega]
    exact (shiftChange c s j).1

theorem translateTap (j : Nat) :
    (translate c s).tap j=c.tap j-↑s := ((translate c s).change j).unique (shiftChange c s j)

private theorem movedChange (j : Nat) :
    Rightmost (frame (run c.x s) (c.P*2^j)) (run c.x s) (c.tap j+↑s) := by
  have z := (c.change j).after s
  rw [Clock.row,Fuse.shifted] at z
  exact z

def moveClock : Clock where
  x := run c.x s
  d := c.d+↑s
  P := c.P
  E := c.E
  B := c.distance
  H i l := by
    rw [←Fuse.shifted]
    exact light_cone fun j u _ => c.H j (by omega)
  L j := by
    rw [show c.d+↑s-↑(c.distance j)=c.tap j+↑s by unfold Clock.tap;omega]
    exact (movedChange c s j).1

theorem moveTap (j : Nat) :
    (moveClock c s).tap j=c.tap j+↑s := ((moveClock c s).change j).unique (movedChange c s j)

def same (d : Clock) (j : Nat) :=
  (second c j ↔ second d j) ∧ (third c j ↔ third d j)

theorem same.symm {c d : Clock} {j : Nat} (h : same c d j) : same d c j :=
  ⟨h.1.symm,h.2.symm⟩

theorem same.trans {c d e : Clock} {j : Nat} (h : same c d j) (g : same d e j) : same c e j :=
  ⟨h.1.trans g.1,h.2.trans g.2⟩

theorem sameTranslate (j : Nat) : same c (translate c s) j := by
  simp only [same,second,third,translateTap]
  omega

theorem sameMove (j : Nat) : same c (moveClock c s) j := by
  simp only [same,second,third,moveTap]
  omega

theorem sameDelay {p : Nat} (g : p%2=1) (e j : Nat) :
    same c (Fuse.delayed c g e) j := by
  simp only [same,second,third,Fuse.carried]
  omega

end Rule30.Coupler.Rank
