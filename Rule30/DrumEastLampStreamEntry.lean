import Rule30.DrumEastLampStreamTable

/-! A fixed pair of western commands opens a second physical Pitch pin
during a slot. Setting only this cell to v delivers (b,v) or
(b,!v) to the usual eastern port. Five later commands choose the sign
and allow a controlled XOR in place of direct transfer. -/
namespace Rule30.DrumEast.Lamp.Stream
open DrumMirror.Rail (Held check)
open Packet Plan.Packed
open Recurrent (frame frame_add)
open Roll (plain safePlain)
open Two.Feedback.Control.Dense (safe)
open EdgeTrain (edit put)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 40000000

def hand (a b c : Bool) :=
  edit (evolve (join 1 19 (input false) (Gate.ready a b false)) 13) 11 c

def output (m : Mode) (f a b v : Bool) :=
  let d := xor v f
  match m with
  | .copy => d
  | .front => xor a (b && d)
  | .rear => xor d (a && b)

def finish (m : Mode) (f : Bool) := route m f++plain 244
def left (c : Bool) := approach++153202::(Gate.stem++[input c])
def after (m : Mode) (f : Bool) := finish m f++plain 81
def right := after .copy false
def offer (c f : Bool) := left c++after .copy f
def control (c f : Bool) := left c++after .front f
def parity (c f : Bool) := left c++after .rear f

theorem safeInput : ∀c,[input c].all safe=true := by decide +kernel

theorem safeFinish (m : Mode) (f : Bool) : (finish m f).all safe=true := by
  have e : ∀u v,(route u v).all safe=true := by
    intro u
    cases u <;> decide +kernel
  rw [finish,List.all_append,e,safePlain];rfl

theorem reaches : ∀a b c,
    check 720 (hand a b c) [input c] (Gate.unpack 1 729 (firstHint a b))
      729 (Gate.ready a b false)=true ∧ (hand a b c).testBit 11=c := by decide +kernel

theorem change : ∀a b c v,edit (hand a b c) 11 v=hand a b v := by decide +kernel

def hint (m : Mode) (f : Bool) : Bool → Bool → Bool → Nat :=
  match m with
  | .copy => if f then reverse else direct
  | .front => if f then mixFlip else mix
  | .rear => if f then combineFlip else combine

abbrev Valid (m : Mode) (f a : Bool) := ∀ b v,
    let z := output m f a b v
    check (size b z) (port b z) (finish m f)
      (Gate.unpack 249 720 (hint m f a b v)) 720 (hand a b v)=true

-- Four outcomes per lemma bound the peak memory of kernel reduction.
private theorem transfer0 : Valid .copy false false := by decide +kernel
private theorem transfer1 : Valid .copy false true := by decide +kernel
private theorem transfer2 : Valid .copy true false := by decide +kernel
private theorem transfer3 : Valid .copy true true := by decide +kernel
private theorem control0 : Valid .front false false := by decide +kernel
private theorem control1 : Valid .front false true := by decide +kernel
private theorem control2 : Valid .front true false := by decide +kernel
private theorem control3 : Valid .front true true := by decide +kernel

private theorem parity0 : Valid .rear false false := by decide +kernel
private theorem parity1 : Valid .rear false true := by decide +kernel
private theorem parity2 : Valid .rear true false := by decide +kernel
private theorem parity3 : Valid .rear true true := by decide +kernel

theorem delivers : ∀m f a,Valid m f a
  | .copy,false,false => transfer0
  | .copy,false,true => transfer1
  | .copy,true,false => transfer2
  | .copy,true,true => transfer3
  | .front,false,false => control0
  | .front,false,true => control1
  | .front,true,false => control2
  | .front,true,true => control3
  | .rear,false,false => parity0
  | .rear,false,true => parity1
  | .rear,true,false => parity2
  | .rear,true,true => parity3

theorem length (c f : Bool) : (offer c f).length=660 := by cases f <;> rfl

theorem controlLength (c f : Bool) : (control c f).length=660 := by cases f <;> rfl

theorem parityLength (c f : Bool) : (parity c f).length=660 := by cases f <;> rfl

variable {x : Row} {ys : List Nat} {a b c f : Bool} {m : Mode}

theorem arrived (h : Held x (left c++ys) 690 (wide a b)) :
    run (frame x 51) 8 11=a ∧ frame x 330 11=c ∧
    Held (frame x 330) ys 720 (hand a b c) := by
  rw [left,List.append_assoc,List.cons_append,List.append_assoc] at h
  obtain ⟨p,u⟩ := emit (h.pass safeApproach (positioned a b)) false
  rw [ordinary,← frame_add] at u
  have e := (u.pass Gate.protectedStem (Gate.before a b false)).pass
    (safeInput c) (reaches a b c).1
  rw [← frame_add,← frame_add] at e
  exact ⟨p,(e.data 11 (by decide)).symm.trans (reaches a b c).2,e⟩

theorem continueAt (h : Held x (after m f++ys) 720 (hand a b c)) (v : Bool) :
    frame (put x 11 v) 249 517=output m f a b v ∧
    Held (frame (put x 11 v) 330) ys 690 (wide b (output m f a b v)) := by
  rw [after,List.append_assoc] at h
  have e : Held (put x 11 v) (finish m f++(plain 81++ys)) 720 (hand a b v) := by
    constructor
    · intro i lo hi
      rw [put,if_neg (by omega)]
      exact h.tape i lo hi
    rw [← change a b c v]
    exact DrumMirror.replace h.data 11 v
  obtain ⟨p,u⟩ := release (e.pass (safeFinish m f) (delivers m f a b v))
  rw [← frame_add,show (finish m f).length=249 by cases m <;> cases f <;> rfl] at u
  rw [show (finish m f).length=249 by cases m <;> cases f <;> rfl] at p
  exact ⟨p,u⟩

theorem accept (h : Held x ((left c++after m f)++ys) 690 (wide a b)) :
    run (frame x 51) 8 11=a ∧ frame x 330 11=c ∧ frame x 579 517=output m f a b c ∧
    Held (frame x 660) ys 690 (wide b (output m f a b c)) := by
  rw [List.append_assoc] at h
  obtain ⟨p,l,u⟩ := arrived h
  have e := continueAt u (frame x 330 11)
  rw [Roll.sameWrite,← frame_add,← frame_add,l] at e
  exact ⟨p,l,e⟩

theorem admit (h : Held x (offer c f++ys) 690 (wide a b)) :
    run (frame x 51) 8 11=a ∧ frame x 330 11=c ∧ frame x 579 517=xor c f ∧
    Held (frame x 660) ys 690 (wide b (xor c f)) :=
  accept (m:=.copy) (c:=c) (f:=f) h

end Rule30.DrumEast.Lamp.Stream
