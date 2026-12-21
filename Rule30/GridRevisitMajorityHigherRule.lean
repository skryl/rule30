import Rule30.GridRevisitMajorityHigherSource
import Rule30.GridRevisitMajorityHigherOrbit

/-!
Physical read and write sites. A finite row has a literal marker input, a list of weighted literal inputs, one more literal operand at its western end and no variable sites elsewhere.
-/
namespace Rule30.Grid.Revisit.Majority
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field
open Twin.Stage
set_option maxHeartbeats 7000000
set_option maxRecDepth 9000
set_option Elab.async false

namespace Higher.Lever
open Rule30.Selector.Weighted (wire site)

variable {k j : Nat} {w : List Nat} {a : Tape} {v : Bool}

theorem bits (k : Nat) (w : List Nat) (a : Tape) (v : Bool) (p : Int) :
    board k w a v p =
      if p< -↑(endRay k w) then false
      else if p= -↑(endRay k w) then v
      else Selector.Weighted.board (weights k w) a setup p := by
  unfold board RingScan.row Selector.Weighted.board RingScan.row sheet reference
  split
  · simp [show ¬p< -↑(endRay k w) by omega,show p≠ -↑(endRay k w) by omega]
  split
  · rw [if_neg (by omega),if_neg (by omega)]
  split
  · rw [if_neg (by omega),if_pos (by omega)]
  rw [if_pos (by omega)]

theorem validSite (hj : j<(weights k w).length) : -↑(endRay k w)<site (weights k w) j := by
  have g := (Selector.Weighted.contained _ hj).1
  unfold endRay ray port
  omega

theorem literal (a : Tape) (v : Bool) (hj : j<(weights k w).length) :
    board k w a v (site (weights k w) j)=a j := by
  have g := validSite hj
  rw [bits,if_neg (by omega),if_neg (by omega),Selector.Weighted.raw _ a setup hj]

theorem last (k : Nat) (w : List Nat) (a : Tape) (v : Bool) :
    board k w a v (-↑(endRay k w))=v := by rw [bits,if_neg (by omega),if_pos rfl]

theorem outside (a : Tape) (v : Bool) (p : Int) (e : p< -↑(endRay k w) ∨ 0<p) :
    board k w a v p=false := by
  rcases e with r|r
  · rw [bits,if_pos r]
  exact if_pos r

theorem single (a : Tape) (v : Bool) (hj : j<(weights k w).length) (z : Bool) (p : Int) :
    board k w (fun m => if m=j then z else a m) v p =
      if p=site (weights k w) j then z else board k w a v p := by
  rw [bits,bits,Selector.Weighted.single _ _ _ hj]
  have g := validSite hj
  by_cases h : p=site (weights k w) j
  · rw [if_pos h,if_pos h,if_neg (by omega),if_neg (by omega)]
  rw [if_neg h,if_neg h]

theorem operand (k : Nat) (w : List Nat) (a : Tape) (v z : Bool) (p : Int) :
    board k w a z p=if p= -↑(endRay k w) then z else board k w a v p := by
  by_cases h : p= -↑(endRay k w)
  · rw [h,last,if_pos rfl]
  rw [bits,bits,if_neg h,if_neg h,if_neg h]

def firstRay (k : Nat) (w : List Nat) := port k w+12
def highRay (k : Nat) (w : List Nat) := ray (port k w) (index k)
def wait (k : Nat) := tick (index k+1)

theorem original (k : Nat) (w : List Nat) (a : Tape) (v : Bool) :
    let x := board k w a v
    let t := date k w a
    let h := odd (value w a)
    let d := data k w a v
    Board.cell x t (firstRay k w)=(!a 0) ∧
    Board.cell x t (highRay k w)=h ∧
    Board.cell x t (endRay k w)=d ∧
    Board.cell x (t+tick (index k)) (highRay k w)=(h ^^ !a 0) ∧
    Board.cell x (t+wait k) (endRay k w)=writes (index k) (a 0) h d := by
  have c := arrive k w a v
  have g := c.run
  rw [Result,←steps_add,←steps_add] at g
  exact ⟨Board.tap c.mark,Board.tap c.high,Board.tap c.data,Board.tap g.1,Board.tap g.2⟩

theorem assigned (k : Nat) (w : List Nat) (a : Tape) (v z : Bool) :
    let x := board k w a v
    let t := date k w a
    let h := odd (value w a)
    let d := data k w a v
    Board.after (Board.put x t (firstRay k w) (!z)) t (wait k) (endRay k w)=
        writes (index k) z h d ∧
    Board.after (Board.put x t (highRay k w) z) t (wait k) (endRay k w)=
        writes (index k) (a 0) z d := by
  have c := arrive k w a v
  exact ⟨Board.edited (c.marker z).run.2,Board.edited (c.digit z).run.2⟩

def gate (k : Nat) := odd ((index k+1)/2)

theorem branch (k : Nat) (w : List Nat) (a : Tape) (v : Bool) :
    let x := board k w a v
    let t := date k w a
    let h := odd (value w a)
    let r := Board.cell x (t+wait k) (endRay k w)
    (Board.after (Board.put x t (firstRay k w) (a 0)) t (wait k) (endRay k w) ≠ r ↔ h=false) ∧
    (Board.after (Board.put x t (highRay k w) (!h)) t (wait k) (endRay k w) ≠ r ↔ (!a 0)=gate k) := by
  have y := (assigned k w a v (!a 0)).1
  rw [Bool.not_not] at y
  have z := (assigned k w a v (!odd (value w a))).2
  dsimp only
  rw [y,z,(original k w a v).2.2.2.2]
  unfold gate writes action
  cases a 0 <;> cases odd (value w a) <;> cases data k w a v <;> cases odd ((index k+1)/2) <;>
    decide

end Higher.Lever

end Rule30.Grid.Revisit.Majority
