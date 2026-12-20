import Rule30.BobbinRelayRailTwentyThreeParallelFieldWriteSeriesLive

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
A single-site input, followed by an infinite train of identical
enabled slots. Both modes use the very same periodic exteriors.
The first release flag of each later slot gives a clocked raw
output at a common place and time in both runs.

The terminal pin of any one slot drives all later contacts.
The second experiment assigns that one cell in a copy. There
are no changes to the ordinary execution.
-/

namespace Field.Write.Series
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x y s : Tape} {n i j k : Nat} {b c d : Bool}


def start (c : Bool) := row (tape c)
def position (c : Bool) (j : Nat) : Int := ↑(event c j)-↑(ray j)
def checkAt (c : Bool) (j k : Nat) : Int :=
  ↑(event c j+(99+96*k):Nat)-↑(ray (j+1+k))
def altered (c : Bool) (j : Nat) (b : Bool) :=
  Rec.trial (start c) (event c j) (position c j) b

theorem one (c : Bool) (u : Int) :
    start c u=if u= -9 then c else start false u := by
  have a (i : Fin 16) (v : Bool) :
      (if i.val=9 then v else (Field.head false).testBit i.val)=(Field.head v).testBit i.val := by
    decide +revert +kernel
  have e : RingScan.replace (tape false) 9 c=tape c := by
    funext i
    rw [RingScan.replace,tape,tape,board,board,Rec.concat,Rec.concat]
    by_cases l : i<16
    · rw [if_pos l,if_pos l]
      exact a ⟨i,l⟩ c
    simp only [if_neg l,if_neg (by omega : i≠9)]
  unfold start
  rw [←e]
  simp only [RingScan.row,RingScan.replace]
  (repeat' split) <;> first | rfl | omega

theorem east (c : Bool) (u : Int) (l : 0<u) : start c u=false := by
  simp [start,RingScan.row,l]

theorem west (c : Bool) (u : Int) (l : u≤ -16) :
    start c (u-152)=start false u := by
  simp only [start,RingScan.row,tape,board,Rec.concat]
  (repeat' split) <;> try omega
  simp only [rules,ones]
  congr 1
  omega

theorem contact (c : Bool) (j : Nat) :
    Rule30.run (start c) (event c j) (position c j)=c :=
  (Machine.ordinary _ _ _).trans (pinAt c j)

theorem output (c : Bool) (j : Nat) :
    Rule30.run (start c) (96*(j+1)+20) (-69-56*↑j)=c := by
  rw [show (-69:Int)-56*↑j=↑(96*(j+1)+20:Nat)-↑(ray (j+1)) by unfold ray port;omega]
  exact (Machine.ordinary _ _ _).trans (positive c j)

theorem physical (c : Bool) (j : Nat) (b : Bool) (t n : Nat) :
    Rule30.run (altered c j b) t (↑(event c j+t:Nat)-↑n)=steps (trial c j b) t n := by
  have e := Rec.placed (tape c) (ray j) (event c j) b (event c j+t) n (by omega)
  rw [Nat.add_sub_cancel_left,Rec.edited,run_eq,run_eq] at e
  exact e.symm

theorem controls (c : Bool) (j : Nat) (b : Bool) (k : Nat) :
    Rule30.run (altered c j b) (99+96*k) (checkAt c j k)=b := by
  obtain ⟨v,w⟩ := changed c j b k
  rw [checkAt,physical,show 99+96*k=79+96*k+20 by omega,
    steps_add,ray,Gate.release (by unfold port;omega) v w]
  cases b <;> simp [amount]

theorem ordinary (c : Bool) (j k : Nat) :
    Rule30.run (start c) (event c j+(99+96*k)) (checkAt c j k)=c := by
  have e : altered c j c=Rule30.run (start c) (event c j) := by
    funext u
    unfold altered Rec.trial
    split
    · subst u
      exact (contact c j).symm
    rfl
  rw [Rule30.run_add,←e,controls]

theorem renewal (c : Bool) (j : Nat) (b : Bool) (k : Nat) :
    let t := event b (k+1)-17
    Rule30.run (altered c j b) t (↑(event c j+t:Nat)-↑(ray (j+1+k)))=b := by
  obtain ⟨v,w⟩ := changed c j b k
  have u := (Gate.tracePin (by unfold port;omega) v w (Nat.le_refl _)).2.1
  dsimp only
  rw [physical,show event b (k+1)-17=79+96*k+(12*amount b (k+1)+17) by unfold event;omega,
    steps_add,ray,u]
  simp

end Field.Write.Series

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
