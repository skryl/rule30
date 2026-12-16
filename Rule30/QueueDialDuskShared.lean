import Rule30.QueueDialDuskTrial

/-! Every public block, width and slot phase agrees at the generated decision, for arbitrarily large numbers of previous commands. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Dusk
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
local notation "flow" => HiddenTile.Ivy.Fifo.line
set_option maxRecDepth 5200
set_option maxHeartbeats 240000
set_option Elab.async false
open Gong (release)
open DoubleRelay.Bobbin.Track hiding frame
local notation "B" => Penta.Path.begin
local notation "T" => Penta.Path.trace
open Glide (block delay doubled grows early late same next hop)
open Gauge (laps measured push grow)

namespace Trial
local notation "machine" => Penta.Binary.source
variable (P : Penta.Tape) (k : Nat) (m : Bool)

def date := stamp (machine P) (word k false) (command k)
def width := front (word k false) (command k)
def farWidth := rear (machine P) (word k false) (command k)
def failed := skips (word k false) (command k)
def point := Glide.next (date P k) (failed k)

theorem parity : command k%3=0 ∧ command k%5=0 := by unfold command copies;omega

theorem ranks (j : Nat) : rank (word k m) j=rank (word k false) j := by
  simp only [rank,base,size]

theorem sites (j : Nat) : target (word k m) j=target (word k false) j := by
  have e := (equal k m).trans (equal k false).symm
  rw [target,target,tap,tap,ranks k m,aligned _ _ e]

theorem entries (j : Nat) : entry (word k m) j=entry (word k false) j := by
  cases j with
  | zero => rfl
  | succ j => rw [entry,entry,sites k m]

theorem equalDate : stamp (machine P) (word k m) (command k)=date P k := by
  have z := (uniform (machine P) (word k m) (word k false) ((size k m).trans (size k false).symm)).1
  rw [date,stamp,stamp,entries k m,mark,mark,z,age,age,common P k m,common P k false,ranks k m]

theorem equalControls :
    let w := word k m
    let n := command k
    front w n=width k ∧ rear (machine P) w n=farWidth P k ∧
      index (machine P) w n=0 ∧ skips w n=failed k := by
  dsimp only
  rw [front,width,front,farWidth,rear,rear,ranks k m,index,produced P k m,produced P k false,count,count,
    failed,skips,skips,sites k m,entries k m]
  exact ⟨rfl,rfl,by unfold command copies;omega,rfl⟩

theorem ready :
    reached (machine P) (word k m) (command k) (date P k) (width k) (farWidth P k) 0 := by
  obtain ⟨v,y⟩ := head P k m
  have g : flow (machine P) (word k m) (command k)≠[] := by rw [y];simp
  obtain ⟨h,r,j,_⟩ := equalControls P k m
  exact (route _ _ _ _ _ _ _ (fun i l => Gauge.prior _ _ _ g i (by omega))).mpr
    ⟨(equalDate P k m).symm,h.symm,r.symm,j.symm⟩

theorem chosen :
    test (stream (machine P) (word k m)) (date P k) (width k) 0 (failed k) m := by
  obtain ⟨v,y⟩ := head P k m
  obtain ⟨h,_,_,q⟩ := equalControls P k m
  have f := (found _ _ _ _ _ y (skips (word k m) (command k)) m).mpr ⟨rfl,rfl⟩
  rw [h,q,equalDate,(parity k).1] at f;exact f

theorem direct :
    bitAt (stream (machine P) (word k m)) (point P k) (width k)=m := by
  exact (chosen P k m).2.2.symm

theorem renewed :
    marker (stream (machine P) (word k m)) (point P k)=m := by
  obtain ⟨_,_,_,q⟩ := equalControls P k m
  have g := restores (machine P) (word k m) (command k)
  rw [equalDate,q,first] at g;exact g

end Trial

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Dusk
