import Rule30.HiddenTileTraversal
import Rule30.CompassBellApertureSevenSoundPortRivetLedgerRelay

/-! One 828-site pace packet per input bit. The common delay line
contains enough ordinary segments to keep the stationary window in
the idle pattern throughout the data traversal. -/
namespace Rule30.TrackBeacon.Line
open HiddenTile Pace
open Ruler (frame)
set_option Elab.async false

abbrev Bits := List Bool

def reserve (n k : Nat) := 72*n+2*k+18
def cutoff (n k : Nat) := 54+714*n+17*k+68*reserve n k
def port (n k : Nat) : Int := -↑(cutoff n k)
def edge (n k : Nat) : Int := port n k+2+78*↑(reserve n k)
def launch (n k : Nat) : Int := edge n k+828*↑n
def start (w : Bits) := 68+714*w.length+17*w.count true
def pieces (k : Nat) (w : Bits) := path w++Balance.blanks (reserve w.length k+1)

theorem room (n k : Nat) : 12≤edge n k := by unfold edge port cutoff reserve;omega

theorem when (w : Bits) : 68+ticks (path w)=start w := by rw [duration,start];omega

theorem size (k : Nat) (w : Bits) :
    launch w.length k-↑(width (pieces k w))=port w.length k-76 := by
  rw [pieces,width_append,Pace.length,(Balance.plain _).1]
  unfold launch edge;omega

def raw (k : Nat) (w : Bits) : Row := fun i =>
  let d := launch w.length k
  if i<d then (Balance.image 0 (pieces k w)).testBit (i-(port w.length k-76)).toNat else
  if i<d+234 then (HiddenTile.initial false).testBit (i-d).toNat else lane false 0 (i-d)

theorem installed (k : Nat) (w : Bits) :
    Installed (raw k w) (launch w.length k) (pieces k w) := by
  constructor
  · apply Balance.cold
    intro i hi
    dsimp only [raw]
    rw [if_pos (by omega),size,show (port w.length k-76+↑i-(port w.length k-76)).toNat=i by omega]
  intro i hi
  dsimp only [raw]
  rw [if_neg (by omega),if_pos (by omega),show
    (launch w.length k+↑i-launch w.length k).toNat=i by omega]

theorem idle (k : Nat) (w : Bits) (t : Nat) (l : t<start w) :
    Cold (frame (raw k w) t) (edge w.length k) t (Balance.blanks (reserve w.length k+1)) := by
  obtain ⟨j,p,s,c,e,_,r⟩ := (installed k w).slice t (by rwa [when])
  have z := c.endOf
  rw [e,Pace.length,show launch w.length k-↑(828*w.length:Nat)=edge w.length k by
    unfold launch;omega] at z
  have g := complete (path w)
  rw [duration] at g
  exact z.phase_eq (by omega)

theorem pulse (k : Nat) (w : Bits) :
    Hot (frame (raw k w) (start w)) (edge w.length k) (Balance.blanks (reserve w.length k+1)) := by
  have h := (installed k w).travel
  rw [when,Pace.length,show launch w.length k-↑(828*w.length:Nat)=edge w.length k by
    unfold launch;omega] at h
  exact h

def fires (x : Row) := ∃j : Int,-10≤j ∧ j≤ -1 ∧ Strip x j 13 mark

theorem receipt {x : Row} {j : Int} {t : Nat}
    (h : Strip (frame x t) j 13 mark) (l : -10≤j+↑t) (u : j+↑t≤ -1) : fires (run x t) := by
  refine ⟨j+↑t,l,u,fun i a => ?_⟩
  rw [show j+↑t+↑i=j+↑i+↑t by omega]
  exact h i a

end Rule30.TrackBeacon.Line
