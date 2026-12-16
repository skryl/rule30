import Rule30.TrackChimeCycleDetect
import Rule30.QuickLibrarySteerAlarm
import Rule30.WatchHeadCanalWelcomeWatch
import Rule30.DoubleRelayBobbinTrackLatchEdgeEmitter
import Rule30.DoubleRelayBobbinTrackLatchPrelude

namespace Rule30.TrackChime.Spindle
open Rule30.DoubleRelay.Bobbin.Track
open Rule30.DoubleRelay.Bobbin
open Rule30.HiddenTile.Ivy.Fifo (Word)
open Rule30.Quick.Seven.Library
open Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
set_option exponentiation.threshold 1024
set_option maxRecDepth 6000
set_option Elab.async false
set_option maxHeartbeats 2000000

/-! The same 137-periodic western half-line works for every
depth and both outcomes. The literal Uniform input begins at 604. -/

def P : Word := [false,true,false,false,true]
def depth (m : Nat) := 13+612*m
def scale (m : Nat) := 2^(depth m)
def marker (m : Nat) := 603+46*scale m
def hops (m : Nat) := marker m/19
def pulse (b : Bool) (k : Nat) :=
  if k=1 then b else (Steer.body true).testBit k
def data (m : Nat) (b : Bool) (j : Nat) :=
  if 604+j<marker m then Steer.base (604+↑j)
  else if 604+j<marker m+32 then pulse b (604+j-marker m) else false
def word (m : Nat) (b : Bool) : Word :=
  List.ofFn fun j : Fin (scale m*55) => data m b j.val
def east (m : Nat) (b : Bool) := TrackUniform.row P (word m b)
def install (m : Nat) (b : Bool) : Row := fun j =>
  if j<599 then Steer.base j else east m b (j-599)

theorem factor (m : Nat) : scale (m+1)=scale m*2^612 := by
  rw [scale,scale,depth,depth,Nat.mul_succ,←Nat.add_assoc,Nat.pow_add]

theorem large (m : Nat) : 8192+m≤scale m := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [factor]
    have a := Nat.mul_le_mul_left (scale m) (by decide +kernel : 2≤2^612)
    omega

theorem residues (m : Nat) : scale m%2603=383 ∧ scale m%12=8 := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [factor,Nat.mul_mod,Nat.mul_mod _ _ 12,ih.1,ih.2]
    decide +kernel

theorem alignment (m : Nat) :
    marker m%137=0 ∧ marker m=19*hops m ∧ 19865+m≤hops m := by
  have := residues m
  have := large m
  unfold hops marker
  omega

theorem size (m : Nat) (b : Bool) : (word m b).length=scale m*55 :=
  List.length_ofFn

theorem digit (m : Nat) (b : Bool) (j : Nat) (l : j<scale m*55) :
    (word m b)[j]?=some (data m b j) := by
  rw [word,List.getElem?_ofFn,dif_pos l]

theorem pad (m : Nat) (b : Bool) : TrackUniform.pad (word m b)=2 := by
  rw [TrackUniform.pad,size]
  have := residues m
  omega

theorem header (m : Nat) (b : Bool) :
    (TrackOrigin.literal (Latch.table P)).data (TrackUniform.pack (word m b)) =
    [true,false,false,false,true]++(word m b ++
      Rotor.Front.Pair.Compass.Queue.data (Latch.table P) ++ [true]) := by
  rw [TrackUniform.layout,TrackUniform.pack,pad]
  simp only [show List.replicate 2 false=[false,false] from rfl,
    List.append_assoc,List.cons_append,List.nil_append]

end Rule30.TrackChime.Spindle
