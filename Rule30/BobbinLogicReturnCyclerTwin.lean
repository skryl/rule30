import Rule30.BobbinLogicReturnCyclerFiveRun

/-!
Interleave two registers, with one active at either side. At each
stage the active register is divided and the other is promoted to
its place. Four of the five digit classes are sufficient for the
two-stack alphabet. Both positions admit a common display time.
-/

namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin
open Five (base reply store renew factor)
open Drift (Sends)
open Action (rep)
open Reel (ticks)
open Calls.Tail (idle fixed)
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000

def Legal (r : Digit) := r.val < 4
instance (r : Digit) : Decidable (Legal r) := inferInstanceAs (Decidable (r.val<4))

structure Op where
  scale : Nat
  add : Nat
  showBit : Bool

def value (o : Op) (x : Nat) := o.scale*x+o.add

def restore : Tape := [3,4,4,4,4,4,4,4,4,4,4,3,3,3]

def warm (west : Bool) (r : Digit) : Tape :=
  if west then
    match r.val with
    | 0 => [4,0,2]
    | 1 => [4,2]
    | 2 => [4,4] ++ restore
    | 3 => [4,1,0]
    | _ => [4,3]
  else
    match r.val with
    | 0 => [4,2]
    | 1 => [1]
    | 2 => [3] ++ restore
    | 3 => [0,0]
    | _ => [2]

def wait (west : Bool) (r : Digit) :=
  warm west r ++ idle (41-(warm west r).length)

theorem quiet (west : Bool) {r : Digit} (e : Legal r) :
    Sends (wait west r) [2] (wait west r) [2] := by
  apply Reel.sound
  decide +revert +kernel

theorem labels (r : Digit) :
    (wait true r).length=41 ∧ (wait false r).length=41 ∧
    wait true r=4::Five.put r::(wait true r).drop 2 ∧
    wait false r=Five.key r::(wait false r).tail := by decide +revert +kernel

def tell (b : Bool) : Tape := if b then [0,0] else [1,1]
def mark (b : Bool) : Digit := if b then 1 else 2
def emit (b : Bool) : Digit := if b then 0 else 1

theorem showFirst (b : Bool) : Sends [emit b] [2] [emit b] [mark b] := by
  cases b <;> exact ⟨rfl,rfl⟩

theorem both (b : Bool) : Sends (tell b) [2] (tell b) [2] := by
  cases b <;> exact ⟨rfl,rfl⟩

def update (o : Op) := tell o.showBit ++ idle 5 ++ factor o.scale
def promote (o : Op) := tell o.showBit ++ idle (factor o.scale).length ++ renew
def cost (o : Op) := 48+(factor o.scale).length

def active (r : Digit) (o : Op) := base r ++ update o
def result (r : Digit) (o : Op) := reply r ++ update o
def passive (west : Bool) (r : Digit) (o : Op) := wait west r ++ promote o

theorem calculate (o : Op) (r : Digit) (x : Nat) :
    Sends (active r o) (store (25*x+r.val)) (result r o) (ticks 2 (o.scale*x)) := by
  have e : Sends (update o) [2] (update o) (ticks 2 o.scale) :=
    ((both o.showBit).thenRun (fixed 5)).thenRun (Five.scalar o.scale)
  have g : Sends (update o) (ticks 2 x) (update o) (ticks 2 (o.scale*x)) := by
    rw [ticks,ticks,Action.rep.mul]
    exact Scale.copies e _
  exact (Five.split r x).thenRun g

theorem load (west : Bool) (o : Op) {r : Digit} (e : Legal r) (y : Nat) :
    Sends (passive west r o) (ticks 2 y) (passive west r o) (store y) :=
  Scale.copies ((quiet west e).thenRun
    (((both o.showBit).thenRun (fixed _)).thenRun Five.returnUnit)) y

theorem sizes (r : Digit) (o : Op) :
    (active r o).length=cost o ∧ (result r o).length=cost o ∧
    ∀p,(passive p r o).length=cost o := by
  have l : (tell o.showBit).length=2 := by cases o.showBit <;> rfl
  have j (n : Nat) : (idle n).length=n := List.length_replicate ..
  have u : (update o).length=7+(factor o.scale).length := by
    rw [update,List.length_append,List.length_append,l,j]
  have a := Five.headers r
  have b := labels r
  rw [active,result,List.length_append,List.length_append,a.1,a.2.1,u,cost]
  refine ⟨by omega,by omega,fun p => ?_⟩
  have w : (wait p r).length=41 := by cases p;exact b.2.1;exact b.1
  rw [passive,List.length_append,w,promote,List.length_append,List.length_append,l,j,
    show renew.length=5 from rfl]
  omega

def enter (left : Bool) (r : Digit) (o : Op) :=
  if left then active r o else passive true r o
def middleIn (left : Bool) (r : Digit) (o : Op) :=
  if left then result r o else passive true r o
def middleOut (left : Bool) (r : Digit) (o : Op) :=
  if left then passive false r o else active r o
def lastIn (left : Bool) (r : Digit) (o : Op) :=
  if left then passive false r o else result r o
def marker (r : Digit) (o : Op) :=
  wait true r ++ (tell o.showBit ++ idle (5+(factor o.scale).length))
def close (r : Digit) (o : Op) := (marker r o).tail ++ [4]

theorem markerSize (r : Digit) (o : Op) : (marker r o).length=cost o := by
  have l : (tell o.showBit).length=2 := by cases o.showBit <;> rfl
  rw [marker,List.length_append,(labels r).1,List.length_append,l,idle,List.length_replicate,cost]
  omega


theorem fit (left : Bool) (r : Digit) (o : Op) :
    (enter left r o).length=cost o ∧ (middleIn left r o).length=cost o ∧
    (middleOut left r o).length=cost o ∧ (lastIn left r o).length=cost o ∧
    (close r o).length=cost o := by
  obtain ⟨i,j,p⟩ := sizes r o
  have t : (enter left r o).length=cost o := by cases left;exact p _;exact i
  have h : (close r o).length=cost o := by
    rw [close,List.length_append,List.length_tail,markerSize,cost]
    simp only [List.length_cons,List.length_nil]
    omega
  cases left
  · exact ⟨t,p _,i,j,h⟩
  · exact ⟨t,j,p _,p _,h⟩

theorem openings (left : Bool) (r : Digit) (o : Op) :
    4::close r o=marker r o++[4] ∧
    close r o=Five.put r::(close r o).tail ∧
    lastIn left r o=Five.key r::(lastIn left r o).tail := by
  obtain ⟨_,_,_,j⟩ := Five.headers r
  obtain ⟨_,_,x,y⟩ := labels r
  refine ⟨?_,?_,?_⟩
  · rw [close,marker,x];rfl
  · rw [close,marker,x];rfl
  · cases left
    · change result r o=Five.key r::(result r o).tail; rw [result,j];rfl
    · change passive false r o=Five.key r::(passive false r o).tail;rw [passive,y];rfl

theorem startPassive (r : Digit) (o : Op) :
    passive true r o=4::Five.put r::(passive true r o).drop 2 := by
  rw [passive,(labels r).2.2.1];rfl

theorem startActive (r : Digit) (o : Op) :
    active r o=4::Five.put r::(active r o).drop 2 := by
  rw [active,(Five.headers r).2.2.1];rfl

theorem startMarker (r : Digit) (o : Op) :
    marker r o=4::Five.put r::(marker r o).drop 2 := by
  rw [marker,(labels r).2.2.1];rfl

theorem startEnter (left : Bool) (r : Digit) (o : Op) :
    enter left r o=4::Five.put r::(enter left r o).drop 2 := by
  cases left
  · exact startPassive _ _
  · exact startActive _ _

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin
