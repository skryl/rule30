import Rule30.GridRevisitMajorityCap
import Rule30.SelectorWeightedMeasureOrbit

/-!
Threshold gates of arbitrary arity. The same two cell observations work for every arity and every threshold, with a linear deadline and input length.
-/
namespace Rule30.Grid.Revisit.Majority
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open Visit Visit.Quad.Pulse.Beat.Toggle.Meet.Lane Echo
open Three (western)
open Ruler (frame)
set_option maxHeartbeats 7000000
set_option maxRecDepth 9000
set_option Elab.async false

open Selector.Weighted
open Selector.Weighted.Measure (units)

def limit (n k : Nat) := 1+9*n+(n+1-k)
def cutoff (n k : Nat) := delay (limit n k)
def encode (v : List Bool) (k : Nat) :=
  close (Measure.row []) (Measure.row v) (cutoff v.length k)
def majority (v : List Bool) := encode v (v.length/2+1)
def zero (v : List Bool) := encode (v.map (!·)) v.length

theorem ready (v : List Bool) : Ready (Measure.row []) (Measure.row v) (units v) :=
  ⟨Measure.west v,Measure.early v,Measure.ready v⟩

theorem population (v : List Bool) : v.count true+v.count false=v.length := by
  induction v with
  | nil => rfl
  | cons b v ih => cases b <;> simp <;> omega

theorem compare (v : List Bool) (k : Nat) :
    units v<limit v.length k ↔ k≤v.count true := by
  have h := population v
  unfold units limit;omega

theorem threshold (v : List Bool) (k : Nat) :
    rings (encode v k) ↔ k≤v.count true :=
  ((ready v).threshold _).trans (compare _ _)

theorem strict (v : List Bool) :
    rings (majority v) ↔ v.length<2*v.count true := by
  rw [majority,threshold]
  omega

theorem none (v : List Bool) :
    rings (zero v) ↔ v.count true=0 := by
  have f : (v.map (!·)).count true=v.count false := by
    induction v with
    | nil => rfl
    | cons b v ih => cases b <;> simp [ih]
  rw [zero,threshold,f]
  have h := population v;omega

theorem signal {v : List Bool} {k : Nat} (h : k≤v.count true) :
    fires (encode v k) (due (units v)) ∧ due (units v)+12≤cutoff v.length k := by
  have g := (compare _ _).mpr h
  exact ⟨(ready v).hit g,by unfold due Post.fire cutoff delay Post.start;omega⟩

theorem rejection {v : List Bool} {k : Nat} (h : v.count true<k) :
    (∀t,¬fires (encode v k) t) ∧
    ∀t,cutoff v.length k≤t → Rule30.run (encode v k) t 0=true := by
  have g : limit v.length k≤units v :=
    Nat.le_of_not_gt (fun q => Nat.not_le_of_lt h ((compare _ _).mp q))
  exact ⟨(ready v).never g,fun _ l=>(ready v).frozen g l⟩

theorem west (v : List Bool) (k : Nat) :
    HiddenTile.Restart.Past (encode v k) (-4*↑(cutoff v.length k)) :=
  outside _ _ _

theorem east (v : List Bool) (k : Nat) (p : Int) (h : 1803+9476*↑v.length<p) :
    encode v k p=false := by
  rw [encode,close,if_neg (by omega),station,HiddenTile.Fir.view]
  exact Measure.east v _ (by omega)

theorem size (n k : Nat) :
    cutoff n k≤3796+18960*n ∧
    4*cutoff n k+1804+9476*n≤16988+85316*n := by
  unfold cutoff delay Post.start limit;omega

end Rule30.Grid.Revisit.Majority
