import Rule30.TrackSignalResult
import Rule30.CompassQueueFlareFocusOrigin

namespace Rule30.TrackSignal.Span
open Rotor.Front.Pair.Compass hiding after bit
open Queue.Fast (Clock raw shape)
open Queue.Binary (age body)
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Ruler (frame)
set_option maxRecDepth 8192
set_option Elab.async false

/-! A blank-exterior origin with a literal cyclic header.
The westernmost one gives the exact age of any strobe. -/

variable (P : Word)
def train := Queue.Flare.Focus.train (raw (table P))
def stride := (train P).period
def edge (n : Nat) : Int := -2*↑(stride P*n)

theorem period : 0<stride P := (train P).active

theorem visible (n : Nat) :
    Center.Edge (frame (train P).seed (stride P*n)) (edge P n) := by
  let t := stride P*n
  have h : Center.Edge (run (train P).seed t) (0-↑t) := (train P).start.after t
  constructor
  · rw [frame,show edge P n+↑(stride P*n)=0-↑t by unfold edge t;omega]
    exact h.1
  intro i l
  rw [frame]
  exact h.2 _ (by unfold edge at l;unfold t;omega)

def clock : Clock where
  x := (train P).seed
  P := stride P
  d := 1
  E := 0
  B j := 1+2*(stride P*2^j)
  H i l := (train P).ready i (show (0:Int)≤i by omega)
  L j := by
    have a := Nat.mul_pos (period P) (Nat.two_pow_pos j)
    rw [show (1:Int)-↑(1+2*(stride P*2^j):Nat)=edge P (2^j) by unfold edge;omega,
        (visible P (2^j)).1,(train P).start.2 _ (show edge P (2^j)<0 by unfold edge;omega)]
    decide

theorem header : Queue.Binary.Loaded (clock P) (table P) := by
  rw [Queue.Binary.Loaded,Queue.Binary.table]
  apply List.ext_getElem
  · rw [List.length_ofFn]
  intro i hi hj
  rw [List.getElem_ofFn]
  let u := raw (table P)
  change HeadSplit.header u.length (Watched.pack u) (1+↑i)=u[i]
  rw [HeadSplit.header,if_neg (by unfold u;omega),if_pos (by unfold u;omega),
      show (1+↑i-(1:Int)).toNat=i by omega,Watched.pack_bit,
      List.getElem?_eq_getElem hj]
  rfl

theorem exposed {a b : Nat} (g : Center.Edge ((clock P).row b) (edge P a)) : a=b := by
  have h := visible P b
  have v : edge P a=edge P b := by
    rcases Int.lt_trichotomy (edge P a) (edge P b) with e|e|e
    · exact False.elim (Bool.noConfusion (g.1.symm.trans (h.2 _ e)))
    · exact e
    exact False.elim (Bool.noConfusion (h.1.symm.trans (g.2 _ e)))
  unfold edge at v
  exact Nat.eq_of_mul_eq_mul_left (period P) (by omega)

end Rule30.TrackSignal.Span
