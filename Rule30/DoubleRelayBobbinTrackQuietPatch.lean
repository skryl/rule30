import Rule30.DoubleRelayBobbinTrackQuietRow

/-! The installed finite patch supplies the only variable parameter of
the external command reader. We use the leftmost occupied coordinate
of the input description, never a bound on future growth. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet
open HiddenTile.Ivy.Fifo (Word)
open TrackBeacon (clock)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
set_option Elab.async false

def bytes (n : Nat) : Nat :=
  if n=0 then 0 else 8+bytes (n/256)
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

def edge (w : Word) : Int := -1-2*↑(age 0 w)
def Left (x : Row) (z : Int) := x z=true ∧ ∀i,i<z → x i=false
def size (z : Int) := bytes ((((-1-z).toNat/2)-3)/2)

theorem head_byte (b : Bool) (w : Word) :
    number (Weave.input (b::w))=(if b then 2 else 1)+256*number (Weave.input w) := by
  rw [Weave.input,List.flatMap_cons,←Weave.input,append]
  cases b <;> rfl

theorem width (w : Word) : bytes (number (Weave.input w))=(Weave.input w).length := by
  induction w with
  | nil => exact show bytes 0=0 by rw [bytes,if_pos rfl]
  | cons b w ih =>
    have d := head_byte b w
    have l : number (Weave.input (b::w))≠0 := by split at d <;> omega
    have e : number (Weave.input (b::w))/256=number (Weave.input w) := by
      split at d <;> omega
    rw [bytes,if_neg l,e,ih,Weave.length,Weave.length,List.length_cons]
    omega

theorem left (w : Word) : Left (board w) (edge w) := by
  refine ⟨?_,fun i e => blank w i (.inl e)⟩
  rw [board,Clock.row,Ruler.frame,show clock.P=1 by rfl,Nat.one_mul,edge,
    show -1-2*↑(age 0 w)+↑(age 0 w)= -1-↑(age 0 w) by omega]
  exact (TrackBeacon.edge _).1

theorem size_from_edge {w : Word} {z : Int} (h : Left (board (Weave.input w)) z) :
    size z=(Weave.input w).length := by
  have d := left (Weave.input w)
  have e : z=edge (Weave.input w) := by
    rcases Int.lt_trichotomy z (edge (Weave.input w)) with l|l|l
    · exact False.elim (Bool.false_ne_true ((d.2 z l).symm.trans h.1))
    · exact l
    exact False.elim (Bool.false_ne_true ((h.2 _ l).symm.trans d.1))
  rw [e,size,edge,age,Nat.pow_zero,Nat.one_mul,←width w]
  congr 1
  omega

end Rule30.DoubleRelay.Bobbin.Track.Quiet
