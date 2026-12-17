import Rule30.BobbinOrbitTape
import Rule30.HiddenTileHollyFourTagPeriod

/-!
Five simultaneous bits on the stationary all-N return. The same
coordinates give the ordinary X and the stop word 01001 after the
contact change. Four ticks later a Z gives the contiguous word Y.
-/
namespace Rule30.ForwardLoom.Bobbin.Orbit
open HiddenTile.Ivy.Fifo (Word)
open HiddenTile.Holly
open HiddenTile.Holly.Home
open HiddenTile.Holly.Home.Four
open HiddenTile.Holly.Home.Four.Station
open HiddenTile.Fir (view)
open Recurrent (frame frame_add)
open Rule30.Packet (Has evolve)
set_option Elab.async false
set_option maxRecDepth 5500
set_option maxHeartbeats 1400000

def glyph (x : Row) : Word := [x 2438,x 2427,x 2424,x 2423,x 2437]
def printout (x : Row) : Word := [x 2426,x 2427,x 2428,x 2429,x 2430]

def active (i : Value) : Word :=
  [X,Z,P,P,O,H,[false,true,true,false,true],[false,true,true,true,true]][i.val]!
def emitted (i : Value) : Word :=
  [[false,true,true,true,false],Y,[true,true,true,false,false],
   [true,false,false,true,false],[false,true,false,false,true],
   [false,false,true,true,true],[true,false,true,true,false],
   [true,false,false,false,true]][i.val]!

def chunk (i : Value) := Ring.packet (shiftBy (Ring.code (items i)) 7)

private theorem computed (i : Value) :
    (let a := evolve (chunk i) 2
     [a.testBit 43,a.testBit 32,a.testBit 29,a.testBit 28,a.testBit 42]=active i) ∧
    (let a := evolve (chunk i) 6
     [a.testBit 27,a.testBit 28,a.testBit 29,a.testBit 30,a.testBit 31]=emitted i) := by
  decide +revert +kernel

variable {x y : Row} {i : Value}

def Display (x : Row) (i : Value) :=
  glyph (run x 301)=active i ∧ printout (run x 305)=emitted i

private theorem fields (h : Has (frame (view x 2550) 23) (-19) 48 (chunk i)) :
    Display x i := by
  have a := h.after (m:=44) 2 (by decide)
  have b := h.after (m:=32) 6 (by decide)
  obtain ⟨e,f⟩ := computed i
  unfold Display glyph printout
  simp only [←e,←f]
  have ra (j : Nat) (lt : j<44) : (evolve (chunk i) 2).testBit j=
      run x 301 (2395+↑j) := by
    have w := a j lt
    unfold frame at w
    rw [Recurrent.translate,←run_add,HiddenTile.Fir.view_run,view] at w
    rw [w]
    congr 1
    omega
  have rb (j : Nat) (lt : j<32) : (evolve (chunk i) 6).testBit j=
      run x 305 (2399+↑j) := by
    have w := b j lt
    unfold frame at w
    rw [Recurrent.translate,←run_add,HiddenTile.Fir.view_run,view] at w
    rw [w]
    congr 1
    omega
  rw [ra _ (by decide),ra _ (by decide),ra _ (by decide),ra _ (by decide),ra _ (by decide),
    rb _ (by decide),rb _ (by decide),rb _ (by decide),rb _ (by decide),rb _ (by decide)]
  exact ⟨rfl,rfl⟩

private theorem shown
    (h : Ring.Stored (frame (view x 2550) 16) (Ring.finish false y) (items i)) :
    Display x i := by
  have u : Store (frame (view x 2550) 16) (carry 7 (carry 2 (Ring.circuit y)))
      (Ring.code (items i)) := by
    rw [←carry_add];exact h
  have a := loop u
  rw [←frame_add] at a
  have f := Ring.before (k:=1) a
  have b : 29≤HiddenTile.Holly.Home.Four.span (shiftBy (Ring.code (items i)) 7) := by
    exact (by decide +kernel : ∀ j : Nibble,29≤HiddenTile.Holly.Home.Four.span j) _
  exact fields (fun j l => f j (by omega))

theorem display (h : Round x i false y) : Display (run x 64012) i :=
  shown (cycles (n:=1) (y:=Ring.finish false (back false y)) h.ring)

theorem alternate (h : Round x i false y) : Display (patch x) (edited i) := by
  have a := turnEdited (y:=Ring.finish false (back false y)) h.ring
  have e : HiddenTile.Holly.Home.Four.switch (mount x)=view (patch x) 2550 := by
    funext j
    simp only [HiddenTile.Holly.Home.Four.switch,patch,mount,view,Hub.replace,
      show (2550:Int)+21=2571 by decide,show (2550:Int)+j=2571 ↔ j=21 by omega]
  rw [e,Ring.alias,adjusted] at a
  exact shown a

end Rule30.ForwardLoom.Bobbin.Orbit
