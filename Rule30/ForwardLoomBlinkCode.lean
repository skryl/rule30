import Rule30.ForwardLoomBlinkEdge

/-! Finite and pointwise infinite installations have the same
calibration on all the command sites retained in a finite one. -/
namespace Rule30.ForwardLoom.Blink
open Glass
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open Rotor.Front.Pair.Compass.Queue (launch)
open Rotor.Front.Pair.Compass.Queue.Flare.Focus (age aged location)
open Rotor.Front.Pair.Compass.Pulse (Word)

variable (u : CTS.Program) (p : Plan) (n : Nat) (w : Word) {i : Nat}

def controls := configure p (root u)
def board := ref u (controls u p) n

theorem calibrated (l : i≤n) : Built p (board u p n) i :=
  all p (root u) (n+1) i (by omega)

theorem finite (l : i≤n) :
    Window (clock u (controls u p) n w) (board u p n) i := by
  let q := panel u (controls u p) n
  let e := launch 0 w
  apply (initial q.c i e).transport (u:=q.finite n e) rfl
  intro t d hd h
  change (q.finite n e).row t (slot (q.finite n e) i-d)=_
  have f := q.lower n e
  have := q.room n e l
  rw [f.point (j:=i) (by omega)]
  exact f.row _ _ (by omega)

theorem pointwise (i : Nat) :
    Window (infinite u (controls u p) w) (board u p i) i := by
  let f := controls u p
  let q := (root u).full f
  let a := board u p i
  let e := launch 0 w
  apply (initial a i e).transport (u:=age q.c e) rfl
  intro t d hd h
  have g : Covers q.c a (slot a i-2) := (root u).frozen f i
  change (age q.c e).row t (slot (age q.c e) i-d)=_
  rw [aged,aged,show slot (age q.c e) i=slot q.c i from location ..,
      show slot (age a e) i=slot a i from location ..,g.point (j:=i) (by omega)]
  exact g.row _ _ (by omega)

theorem fixed : Window (board u p n) (board u p n) i := by
  apply (initial (board u p n) i 0).transport (Glass.zero u (controls u p) n)
  intro t d _ _
  rw [aged,Nat.zero_add,slot,slot,location,board]

end Rule30.ForwardLoom.Blink
