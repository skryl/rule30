import Rule30.CanalSpareBoard

namespace Rule30.Copper.Spare
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Queue.Dial.Collision (Wire)
open Pulse (Word)
open Queue.Binary (age body)
open Queue.Flare.Focus.Path (live state)
open Queue.Tower.Sentry.Canal
open Repetition
open Ruler (frame)
open GuardFork (Socket)
open Dart (Ray)
set_option maxRecDepth 4096
set_option Elab.async false
variable (q : Socket) (v : Word)

/-! A resident Binary program and the selected physical ray. -/
variable (n : Nat)
local notation "s" => link q n
def anchor := site q n-↑q.tick
def header := anchor q n+height q

theorem above : 0<header q n := by
  have := positive q n
  have := tall q
  unfold header anchor;omega

theorem atDate (i : Int) (h : anchor q n≤i) :
    frame (seed q v n) q.tick i=actual q v (i-anchor q n) := by
  change run (seed q v n) (s).time (i+↑q.tick)=_
  rw [east _ _ _ _ (by unfold anchor at h;omega),
    show i+↑q.tick-site q n=i-anchor q n by unfold anchor;omega]

theorem literal (i : Int) (l : header q n≤i) :
    seed q v n i=q.base (i-header q n) := by
  let d := -header q n
  have g : Edge.Finite q.base := ⟨↑q.width,fun j h => q.north j (Int.le_of_lt h)⟩
  rw [show i-header q n=d+i by unfold d;omega]
  change _=Copper.place q.base d i
  refine Edge.previous (finite q v n) (Atlas.translated g d) (t:=q.tick) ?_ i l
  intro j k
  have h := tall q
  have u : anchor q n+height q≤j := k
  rw [atDate _ _ _ _ (by omega),high _ _ _ (by omega),Atlas.shiftFrame,
    show j-anchor q n-height q=d+j by unfold d header;omega]
  exact (q.clock.fixed _ _ (show 0≤d+j by unfold d header;omega)).symm

theorem west : Lower (seed q v n) 0 5 := by
  have l : (s).Loaded (actual q v 0 || actual q v 1) (seed q v n) := by
    refine ⟨?_,?_⟩
    · intro i g
      rw [placed,board,if_pos (show i<site q n from g)]
      rfl
    change (run _ _ (site q n) || run _ _ (site q n+1))=_
    rw [east q _ _ _ (by omega),east q _ _ _ (by omega),Int.sub_self,
      show site q n+1-site q n=1 by omega]
  have y := Copper.rewound ((s).fitted _ l).1.1
  have t := Coupler.downstream y 1
  rwa [show (s).hub-41*↑(s).contact-41*↑(1:Nat)=0 by
    unfold Wire.hub Wire.links; have : (s).extra=0 := rfl;omega] at t

def clock : Clock where
  x := seed q v n
  d := header q n
  P := q.period
  E := age 0 v
  B j := Copper.locate (seed q v n) (header q n) 0 (q.period*2^j)
  H i h := by
    let d := -header q n
    have z (j : Int) (l : header q n≤j) :
        seed q v n j=Copper.place q.base d j := by
      rw [literal q v n _ l,Copper.place,show d+j=j-header q n by unfold d;omega]
    rw [Ruler.same z _ _ h,z _ h,Atlas.shiftFrame,Copper.place]
    exact q.returns _ (by unfold d;omega)
  L j := Copper.found (west q v n) (Int.le_of_lt (above q n)) (q.dyad j)

end Rule30.Copper.Spare
