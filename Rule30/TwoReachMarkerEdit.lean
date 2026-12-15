import Rule30.TwoReachMarkerSeries
import Rule30.TwoReachMonitorSerial

/-!
At any inter-job handoff, edit one physical site in the live row.
The altered orbit has the opposite mode at every later handoff.
This includes both early and late events inside those jobs. The
entire unread ray and each packet agree with the alternate run.
-/
namespace Rule30.Two.Reach.Marker.Series
open Feedback.Five (State Held packet eval compose)
open Feedback.Five.Serial (Input words)
open Recurrent (frame toggle)
open First

def past (f : Tape) : Nat → List Bool
  | 0 => []
  | j+1 => head f j++moves (f j).x (f j).y (f j).width++cross

def contact (f : Tape) (j : Nat) := (past f j).length

theorem join (f : Tape) (j : Nat) : head f j=past f j++[false,true] := by
  cases j
  · rfl
  simp only [head,past,Job.code,bracket,List.append_assoc]

theorem before (f : Tape) (j : Nat) : boundary f j=contact f j+2 := by
  rw [←length,join,List.length_append]
  rfl

theorem pending (f : Tape) (j : Nat) :
    words (input f) (contact f j)=past f j := by
  have e := exact_head f j
  rw [before,Dense.words_join,join] at e
  exact List.append_inj_left e (Dense.words_length _ _)

theorem arriving (f : Tape) (v : Bool) (j : Nat) :
    eval (words (input f) (contact f j)) (pack v true)=pack (mode f v j) true := by
  rw [pending]
  cases j
  · rfl
  rename_i j
  rw [past,compose,compose,handoff,compare (f j).left (f j).right,reset]
  rfl

def physical (a : Bool) (f : Tape) := if a then Monitor.expand (input f) else input f
def pendingTape (a : Bool) (f : Tape) (j : Nat) :=
  Dense.drop (physical a f) (position a (contact f j))

theorem canonical (a : Bool) (f : Tape) (v : Bool) :
    board a f v=Dense.row (physical a f) (pack v true) := by
  cases a
  · rfl
  exact (Monitor.unchanged _ _).symm

theorem stored (a : Bool) (f : Tape) (v : Bool) (j : Nat) :
    Held (atCommand a f v (contact f j)) (Dense.tape (pendingTape a f j))
      (pack (mode f v j) true) := by
  have d := (Marker.visit a (input f) (pack v true) (contact f j)).2
  rw [arriving] at d
  refine ⟨?_,d⟩
  rw [atCommand,canonical]
  exact (Dense.visit _ _ _).2.base

def timeCut (a : Bool) (f : Tape) (j : Nat) := time a (contact f j)
def point (a : Bool) (f : Tape) (j : Nat) := site a (contact f j)+7
def edited (a : Bool) (f : Tape) (v : Bool) (j : Nat) :=
  toggle (run (board a f v) (timeCut a f j)) (point a f j)

theorem single (a : Bool) (f : Tape) (v : Bool) (j : Nat) (i : Int) :
    edited a f v j i≠run (board a f v) (timeCut a f j) i ↔ i=point a f j :=
  Recurrent.toggle_one _ _ _

theorem rejoin (a : Bool) (f : Tape) (v : Bool) (j : Nat) :
    Held (toggle (atCommand a f v (contact f j)) 7) (Dense.tape (pendingTape a f j))
      (pack (mode f (!v) j) true) := by
  have h := stored a f v j
  rw [alternate]
  refine ⟨fun i hi => (if_neg (by omega : i≠7)).trans (h.base i hi),?_⟩
  have g := Recurrent.changed h.data 7
  rw [show (0:Int)+↑(7:Nat)=7 by rfl,show 1<<<7=2^7 by rfl,switch] at g
  exact g

def later (a : Bool) (f : Tape) (v : Bool) (j k : Nat) : Row := fun i =>
  run (edited a f v j) (time a k-timeCut a f j) (site a k+i)

theorem alignment (a : Bool) (f : Tape) (v : Bool) (j k : Nat) (h : contact f j≤k) :
    later a f v j k=
      frame (toggle (atCommand a f v (contact f j)) 7)
        (3*(position a k-position a (contact f j))) := by
  have l : position a (contact f j)≤position a k := by
    cases a
    · exact h
    exact Feedback.Five.Serial.monotone h
  have u : toggle (atCommand a f v (contact f j)) 7=
      fun i => edited a f v j (i-18*position a (contact f j)) := by
    funext i
    rw [toggle,coordinates,edited,toggle,timeCut,point,site]
    rw [show -18*(position a (contact f j):Int)+i=i-18*position a (contact f j) by omega]
    split <;> split <;> first | rfl | omega
  rw [u]
  funext i
  unfold later timeCut time site frame
  rw [Recurrent.translate]
  congr 1 <;> omega

theorem same (a : Bool) (f : Tape) (v : Bool) (j k : Nat) (h : contact f j≤k)
    (i : Int) (hi : i<8) : later a f v j k i=atCommand a f (!v) k i := by
  have l : position a (contact f j)≤position a k := by
    cases a
    · exact h
    exact Feedback.Five.Serial.monotone h
  let w := position a k-position a (contact f j)
  have b := Dense.advance (rejoin a f v j) w
  have c := Dense.advance (stored a f (!v) j) w
  rw [atCommand,←Recurrent.frame_add,show 3*position a (contact f j)+3*w=3*position a k by
    unfold w;omega] at c
  rw [alignment a f v j k h]
  by_cases e : i<0
  · exact (b.base i e).trans (c.base _ e).symm
  have q := (b.data i.toNat (by omega)).symm.trans (c.data _ (by omega))
  rw [show (0:Int)+↑i.toNat=i by omega] at q
  exact q

end Rule30.Two.Reach.Marker.Series
