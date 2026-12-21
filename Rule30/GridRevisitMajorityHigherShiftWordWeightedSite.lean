import Rule30.GridRevisitMajorityHigherShiftWordSite
import Rule30.GridRevisitMajorityHigherShiftWordWeighted

/-!
Diagonally fitted operands following a weighted sum still have
their first differing raw cell at the expected tick-zero address.
-/
namespace Rule30
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field
open Twin.Stage
open Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.Meet.Lane
set_option maxHeartbeats 1100000
set_option maxRecDepth 3200
set_option Elab.async false

namespace Selector.Weighted

private theorem commonImage (s : List Nat) (a : Tape) {x y : Tape} {n : Nat}
    (d : ∀j<n,x j=y j) : ∀i<width s+n,image (line s a x) i=image (line s a y) i := by
  intro i l
  induction s generalizing a i with
  | nil =>
    rw [line,line,slow_draw,slow_draw]
    split
    · rfl
    rw [width] at l
    exact fillLocalMany d _ _ (by omega)
  | cons m s ih =>
    rw [line,line,picturePiece,picturePiece]
    split
    · rfl
    rw [width] at l
    exact ih _ _ (by omega)

theorem commonPayload (s : List Nat) (a : Tape) {x y : Tape} {n : Nat}
    (d : ∀j<n,x j=y j) (p : Int) (l : -↑(cut s+n:Nat)<p) :
    board s a x p=board s a y p := by
  have h : ∀i<354+n,Reset.setup x i=Reset.setup y i := by
    intro i g
    have w : Field.width Reset.route=354 := rfl
    rw [Reset.setup,Reset.setup]
    by_cases v : i<Field.width Reset.route
    · exact Field.early _ _ _ _ v
    rw [show i=Field.width Reset.route+(i-Field.width Reset.route) by omega,Field.late,Field.late]
    exact Zero.Cycle.undo d _ _ (by omega)
  have e := commonImage s a (Zero.Cycle.undo h (stack (base s)))
  rw [board,board,RingScan.row,RingScan.row]
  split
  · rfl
  by_cases c : (-p).toNat<168
  · exact header _ _ c
  obtain ⟨j,g⟩ := Nat.exists_eq_add_of_le (by omega : 168≤(-p).toNat)
  rw [g,seed,seed]
  refine (congrFun (display _) j).trans ((e j ?_).trans (congrFun (display _) j).symm)
  unfold cut ray at l
  omega

end Selector.Weighted

namespace Grid.Revisit.Majority.Higher.Shift.Word.Weighted
open LampStop.Borrow.Script (Job)
open Field.Crystal

variable {u w z : List Bool}

private theorem samePayload (x y : Tape) :
    ∀i<783+15,Layout.payload x i=Layout.payload y i := by
  have e : ∀i<15,Shift.load x i=Shift.load y i := by
    intro i l
    rw [Shift.load,Shift.load,Crystal.plate,Crystal.plate,Rec.concat,Rec.concat,if_pos l,if_pos l]
  intro i l
  rw [Layout.payload,Layout.payload,Digit.load,Digit.load,Crystal.plate,Crystal.plate,Rec.concat,Rec.concat]
  split
  · rfl
  have g : Digit.width .low=783 := rfl
  exact Zero.Cycle.undo e _ _ (by omega)

theorem panel (s : List Nat) (r : Nat) (w : List Bool) (v : List Job) (a : Tape) :
    Word.Panel (board s r w v a) (time s) (origin (time s) r w v) (positive s a) := by
  have h := issued s r w v a
  refine ⟨h.lead,?_⟩
  rw [show origin (time s) r w v-1=site s r w v+1 by unfold site;omega]
  exact h.side

theorem location (s : List Nat) (a : Tape) (e : w.length=z.length)
    (u : List Bool) (r : Nat) (v : List Job) :
    Rightmost (board s r (u++false::w) v a) (board s r (u++true::z) v a)
      (address (time s) r (u++false::w) v u.length) := by
  apply Installed.location (installed _ _ _ _ _) (installed _ _ _ _ _) e
    (panel _ _ _ _ _) (panel _ _ _ _ _)
  intro i l
  have q := aligned (w:=u++false::w) (z:=u++true::z) (time s) r v (by simp [e])
  rw [board,board,center,center,site,site,←q,Layout.board,Layout.board]
  apply Selector.Weighted.commonPayload _ _ (samePayload _ _)
  unfold Layout.axis Lever.port
  unfold time at *
  omega

end Grid.Revisit.Majority.Higher.Shift.Word.Weighted

end Rule30
