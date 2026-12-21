import Rule30.GridRevisitMajorityHigherScript
import Rule30.SelectorWeightedFinite

/-!
Arbitrary runs of serial arithmetic from a generated write, on a finite patch. The same raw program is used in both control regimes. A blocked marker cannot influence any subsequent register in the script interval.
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

namespace Higher.Lever.Repeat
open Field.Crystal
open LampStop.Borrow (Port)
open Diagonal (Digit)
open Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.Meet.Lane

variable {x z : Tape} {n j p k t r a : Nat} {b d : Bool} {v : List Digit}

def programStock (k : Nat) (d : Bool) (v : List Digit) := Digit.load .low (cable k d v)
def size (k : Nat) (v : List Digit) := 783+13+index k+1+span v
def supply (k : Nat) (w : List Nat) (d : Bool) (v : List Digit) (a : Tape) :=
  Selector.Weighted.seed (weights k w) a (Reset.setup (programStock k d v))
def clip (k : Nat) (w : List Nat) (d : Bool) (v : List Digit) (a : Tape) :=
  Selector.Weighted.boardTape (weights k w) a (programStock k d v) (size k v)
def board (k : Nat) (w : List Nat) (d : Bool) (v : List Digit) (a : Tape) :=
  RingScan.row (clip k w d v a)
def duration (k : Nat) (w : List Nat) (a : Tape) :=
  beginAt k w+delay k (value w a)
def place (k : Nat) (w : List Nat) (a : Tape) := origin (duration k w a) (output (port k w) k)

theorem pins (k : Nat) (w : List Nat) (d : Bool) (v : List Digit) (i : Int) :
    Selector.Wire (Selector.Weighted.wire (weights k w) i)
      (fun a => board k w d v a i) := Selector.Weighted.fixedWire _ _ _ _

theorem blank (k : Nat) (w : List Nat) (d : Bool) (v : List Digit) (a : Tape) (i : Int)
    (e : i< -↑(Selector.Weighted.cut (weights k w)+size k v:Nat) ∨ 0<i) :
    board k w d v a i=false := Selector.Weighted.blank _ _ _ _ e

theorem pinsAt (k : Nat) (w : List Nat) (d : Bool) (v : List Digit) (a : Tape)
    (j : Nat) (e : j<(weights k w).length) : board k w d v a (Selector.Weighted.site (weights k w) j)=a j :=
  Selector.Weighted.input _ _ _ _ e

theorem arm (k : Nat) (w : List Nat) (d : Bool) (v : List Digit) (a : Tape) :
    let y := steps (supply k w d v a) (beginAt k w)
    live y (port k w) (power k (value w a)) (a 0) ∧ drop y (port k w)=cable k d v := by
  obtain ⟨h,u⟩ := Selector.Weighted.prepared (weights k w) a (programStock k d v)
  obtain ⟨e,f⟩ := Digit.launch (q:=.low) (i:=Selector.Weighted.total (weights k w) a)
    (s:=cable k d v) (by unfold Selector.Weighted.cut;omega) h u
  rw [weighted,Digit.bit,show (4*power k (value w a)+(a 0).toNat)/4=power k (value w a)
    by cases a 0 <;> simp <;> omega,
    show decide ((4*power k (value w a)+(a 0).toNat)%2=1)=a 0 by cases a 0 <;> simp <;> omega] at e
  rw [←steps_add] at e f
  exact ⟨e,f⟩

theorem kept (k : Nat) (w : List Nat) (d : Bool) (v : List Digit) (a : Tape)
    (t j : Nat) (e : j≤output (port k w) k+span v) :
    steps (supply k w d v a) t j=steps (clip k w d v a) t j :=
  Selector.Weighted.unchanged _ _ _ _ t j (by unfold output ray port at e; unfold size;omega)

theorem enabled (k : Nat) (w : List Nat) (d : Bool) (v : List Digit) (a : Tape)
    (e : index k%2=0) (l : value w a=stride (span v) r) :
    Port (Rule30.run (board k w d v a) (duration k w a)) (place k w a) (d ^^ !a 0) v := by
  obtain ⟨h,p⟩ := arm k w d v a
  rw [l] at h
  have g := active (by unfold port;omega) e h p
  rw [←l,←steps_add] at g
  apply interpret
  exact ⟨(kept k w d v a _ _ (by omega)).symm.trans g.1,
    fun j hj => (kept k w d v a _ _ (by omega)).symm.trans (g.2 j hj)⟩

theorem muted (k : Nat) (w : List Nat) (d : Bool) (v : List Digit) (a c : Tape)
    (e : index k%2=0) (l : value w a=value w c) (u : odd (value w a)=true)
    (t j : Nat) (m : 2*t+j≤span v) :
    let q := output (port k w) k+2*t+j
    Board.cell (board k w d v a) (duration k w a+t) q =
    Board.cell (board k w d v c) (duration k w c+t) q := by
  obtain ⟨h,p⟩ := arm k w d v a
  obtain ⟨h',p'⟩ := arm k w d v c
  rw [←l] at h'
  have g := blocked (by unfold port;omega) e u h p h' p' t j
  rw [←steps_add,←steps_add,←Nat.add_assoc] at g
  have z := (kept k w d v a _ _ (by omega)).symm.trans (g.trans (kept k w d v c _ _ (by omega)))
  unfold duration
  rw [←l]
  exact (Board.tap z).trans (Board.tap (x:=clip k w d v c) (t:=beginAt k w+delay k (value w a)+t)
    (n:=output (port k w) k+2*t+j) rfl).symm

end Higher.Lever.Repeat

end Rule30.Grid.Revisit.Majority
