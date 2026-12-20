import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatWestStream

/-!
Four same-size suffixes load the four possible starting counts
independently of the sign. All preserve the incoming accumulator,
and none imposes conditions beyond it.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West
open Rule30.Transit.West
open Carrier (ray)
set_option maxRecDepth 7000
set_option maxHeartbeats 4200000

def preset : Bool → Bool → Script
  | false,false => [(false,4),(false,14),(true,9),(false,12),(false,6),(false,4)]
  | false,true  => [(true,7),(false,6),(false,9),(false,6),(false,12),(true,8)]
  | true,false  => [(false,12),(false,4),(true,8),(true,8),(false,9),(false,3)]
  | true,true   => [(true,7),(false,12),(false,6),(false,6),(true,7),(false,6)]

def emitted (b d q : Bool) :=
  fringe ((Gates.tape 0 (preset d q)).foldl send (15,Gates.acc b))

theorem packing : ∀b d q,
    (preset d q).length=6 ∧ Gates.result (preset d q) b=b ∧
    covers (grow (emitted b d q) 8) (8,cap b false) ∧
    covers (grow (emitted b d q) 268) (shaft b q (b == d)) := by
  decide +kernel

variable {x : Row} {n : Nat} {b d q : Bool}

theorem Loaded.stream (h : Loaded x n (preset d q) b) (s : 4∣n) :
    Known (ray x (n+103)) (emitted b d q) := by
  have a : Gates.tape n (preset d q)=Gates.tape 0 (preset d q) := by
    rw [Gates.tape,Gates.tape,show Gates.phase (n+7)=Gates.phase (0+7) by
      apply Fin.ext;simp only [Gates.phase];omega]
  have r := streamIn h
  rw [a,←List.append_nil (Gates.tape 0 (preset d q))] at r
  have e := r.execute.raw
  rw [←Carrier.add,show (Gates.tape 0 (preset d q)).length=103 by
    rw [Gates.tape,List.length_append,Gates.length,Gates.finish_size,(packing b d q).1]] at e
  exact e

structure Initialized (x : Row) (t : Nat) (b d q : Bool) : Prop where
  emit : Fan x t false b
  state : Known (ray x (poll t 0)) (shaft b q (b == d))

theorem Loaded.initialized (h : Loaded x n (preset d q) b) (s : 4∣n) :
    Initialized x (n+103) b d q := by
  obtain ⟨l,z,c,v⟩ := packing b d q
  have h0 := h.released s
  rw [z,show Gates.done n (preset d q)=n+103 by unfold Gates.done;rw [l]] at h0
  have g := h.stream s
  have r := (h0.growth (s:=0) (by decide) g 8).narrow c
  have y : (cap b false).testBit 7=(b && false) := by cases b<;>decide
  exact ⟨⟨h0,(r 7 (by dsimp only;decide)).symm.trans y⟩,(h0.growth (s:=0) (by decide) g 268).narrow v⟩

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West
