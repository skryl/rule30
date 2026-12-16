import Rule30.QueueVetoDistinctClock

/-! The stationary interior site is read before the second moving
head is due. Edits to it and either head are optional diagnostics. -/
namespace Rule30.QueueVeto.Distinct
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Fast (Top)
open HiddenTile.Ivy.Fifo (Word line)
open Penta
open Penta.Needle (Counts Loaded Stamp View Key)
open Penta.Match.Tide (Lane)
open Both (program word initial tape answer rankBit touch)
open Pin.Passage (Verdict)
open Tidepool (Pool)
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

def first (i : Bool) : Shot := ⟨519,9,A,i,by decide,by decide⟩
def relay (k : Bool) : Shot := ⟨1298,0,C,k,by decide,by decide⟩
def last (j : Bool) : Shot := ⟨101,9,B,j,by decide,by decide⟩
def shots (i k j : Bool) := [first i,relay k,last j]

def film (a b : Bool) (ss : List Shot) := Series.movie (shift date) ss (row a b)
def expected (a b i k j : Bool) := answer (a ^^ i ^^ k) (b ^^ j)

variable (a b i k j : Bool)

theorem natural (t : Nat) : film a b (shots false false false) t=run (row a b) t :=
  Series.natural _ _ _ (by simp [shots,first,relay,last]) t

namespace Packed
open Both.Packed (few advance change bitMask)
open TideKernel (blocks)

def boot (a b : Bool) := literal a b <<< 2
def previous (a b i : Bool) := change (boot a b) 519 A i 9
def readC (a b i : Bool) := advance (previous a b i) 1298
def post (a b i k : Bool) := change (previous a b i) 1298 C k 0
def readB (a b i k : Bool) := advance (post a b i k) 101
def final (a b i k j : Bool) := change (post a b i k) 101 B j 9
def output (a b i k j : Bool) := (advance (final a b i k j) 9787).testBit 0

theorem initial : Lane (Tidepool.input (feed a b)) (boot a b) := by
  intro r
  refine Tidepool.tape (n:=r+1) ?_ r (by omega)
  intro s _
  simp [feed]

theorem atSite (ss : List Shot) (t x : Nat) (l : Series.time ss≤t) (r : t≤date) (d : 6≤x) :
    film a b ss t (↑x+shift date)=
      (advance (Series.packed ss (boot a b)) (t-Series.time ss)).testBit (x-6) := by
  have h := (linked opening (feed a b) ss r).east x (by unfold edge;omega)
  refine h.trans ?_
  have e := Series.reading ss (Tidepool.pool _) (initial a b) l (x-6)
  rwa [show 6+((↑(x-6):Int))=x by omega] at e

theorem interior :
    film a b [first i] 1826 376133=(readC a b i).testBit 730 := by
  have h := atSite a b [first i] 1826 C (by change 528≤1826;decide) (by decide) (by decide)
  rw [measurements.2.2.2.1] at h
  rw [h,show Series.packed [first i] (boot a b)=previous a b i by rfl]
  rfl

theorem late :
    film a b [first i,relay k] 1927 377347=(readB a b i k).testBit 1944 := by
  have h := atSite a b [first i,relay k] 1927 B (by change 1826≤1927;decide) (by decide) (by decide)
  rw [measurements.2.2.2.2.1] at h
  rw [h,show Series.packed [first i,relay k] (boot a b)=post a b i k by rfl]
  rfl

theorem endBit :
    Series.movie 0 (shots i k j) (Tidepool.input (feed a b)) date 6=output a b i k j := by
  have h := Series.reading (shots i k j) (t:=date) (Tidepool.pool _) (initial a b)
    (by change 1936≤11723;decide) 0
  rw [show Series.packed (shots i k j) (boot a b)=final a b i k j by rfl] at h
  exact h

end Packed

end Rule30.QueueVeto.Distinct
