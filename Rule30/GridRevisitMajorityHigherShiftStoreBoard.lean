import Rule30.GridRevisitMajorityHigherShiftStoreProgram
import Rule30.GridRevisitMajorityHigherShiftBoard
import Rule30.GridRevisitMajoritySignedZeroLayout

/-!
The two actual oscillator launchers realize the register interface.
Every processor operand occurs in just one original cell. The west
carrier and all other cells are independent of their values.
-/
namespace Rule30.Grid.Revisit.Majority.Higher.Shift.Store
open LampStop.Borrow.Script (Job)
open RingScan (Tape)
open HiddenTile.Fir (view)
set_option maxHeartbeats 1300000
set_option Elab.async false

namespace Weighted
open Selector.Weighted (total)

def time (s : List Nat) := Layout.contact s 0
def base (s : List Nat) (p : Int) := p-2-Layout.axis s 0 0
def source (s : List Nat) (a : Tape) : Device := fun g p=>Layout.board s g a (base s p)
def high (s : List Nat) (a : Tape) := decide (0<total s a)
def center (s : List Nat) (i : Nat) := base s (origin (time s) i)
def pin (s : List Nat) (n i m j : Nat) := ↑(slide n i m)+Layout.pin s (center s i) j

theorem offers (s : List Nat) (a : Tape) : Offers (source s a) (time s) (high s a) := by
  intro p r w f
  have q := Word.start (Layout.first s (Word.image r w f) a (base s p))
  rw [show Layout.axis s (base s p) 0+2=p by unfold Layout.axis base;unfold Layout.axis;omega] at q
  exact q

variable (s : List Nat) (a : Tape) (r : Nat) (w : List Bool) (q : List Job)
  (i m : Nat) (v : Arithmetic.Tape)

theorem input {j : Nat} (l : j<s.length) :
    board (source s a) (time s) r w q i m v (pin s (release (time s) r w q) i m j)=a j := by
  rw [board,row,view,pin,Int.neg_add_cancel_left]
  exact Layout.raw _ _ _ _ l

theorem fixed (d : Tape) (p : Int)
    (l : ∀j<s.length,p≠pin s (release (time s) r w q) i m j) :
    board (source s a) (time s) r w q i m v p=board (source s d) (time s) r w q i m v p := by
  apply Layout.fixed
  intro j g
  have e := l j g
  unfold pin center at e
  omega

theorem east (p : Int) (l : ↑(slide (release (time s) r w q) i m)+center s i<p) :
    board (source s a) (time s) r w q i m v p=false := by
  apply Layout.east
  unfold center at l
  omega

end Weighted

namespace Counter
open Signed
open Signed.Zero (Contact)
open Signed.Zero.Layout (total)

def time (p : List Op) := Script.date p.length
def source (p : List Op) (a : Input) : Device := fun g j=>Signed.Zero.Layout.board p a g (j-1)
def high (p : List Op) (a : Input) := decide (0<total p a)
def center (p : List Op) (i : Nat) := origin (time p) i-1
def pin (p : List Op) (n i m : Nat) (j : Fin p.length) :=
  ↑(slide n i m)+Signed.Zero.Layout.pin p (center p i) j

theorem offers {p : List Op} {a : Input} (d : Safe p a 0) :
    Offers (source p a) (time p) (high p a) := by
  intro j r w f
  have h := Signed.Zero.Layout.first d (Word.image r w f) (j-1)
  have g : Word.Route (run (source p a (Word.image r w f) j) (time p))
      (j-1-1+2) (high p a) r w f := by
    refine ⟨h.breaks,?_⟩
    rw [show j-1-1+2-1=j-1-1+1 by omega]
    exact h.motion
  rw [show j-1-1+2=j by omega] at g
  exact g

variable (p : List Op) (a : Input) (r : Nat) (w : List Bool) (q : List Job)
  (i m : Nat) (v : Arithmetic.Tape)

theorem input (j : Fin p.length) :
    board (source p a) (time p) r w q i m v (pin p (release (time p) r w q) i m j)=a j := by
  rw [board,row,view,pin,Int.neg_add_cancel_left]
  exact Signed.Zero.Layout.input _ _ _ _ _

theorem fixed (d : Input) (j : Int) (l : ∀k,j≠pin p (release (time p) r w q) i m k) :
    board (source p a) (time p) r w q i m v j=board (source p d) (time p) r w q i m v j := by
  apply Signed.Zero.Layout.fixed
  intro k
  have e := l k
  unfold pin center at e
  omega

theorem east (j : Int)
    (l : ↑(slide (release (time p) r w q) i m)+center p i+↑(Script.center p.length)<j) :
    board (source p a) (time p) r w q i m v j=false := by
  apply Signed.Zero.Layout.east
  unfold center at l
  omega

end Counter

end Rule30.Grid.Revisit.Majority.Higher.Shift.Store
