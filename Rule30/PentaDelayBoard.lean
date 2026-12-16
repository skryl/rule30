import Rule30.PentaDelayExit

/-! A finite patch carrying either bit on the fixed Dwell background. All timings are compiled independently of that bit, with no restrictions on the eastern continuation. -/
namespace Rule30.Penta.Delay
open Rule30.Two.Feedback
open Five (Live Held packet load act eval compose)
open Five.Dwell (profile)
open Print (stepBy pulse)
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
variable {x y : Row} {s : Digit} {b : Bool} {u v : Word}

def board (w : Word) (east : Row) (b : Bool) : Row := fun i =>
  if i<0 then load w endRow i else if i<8 then (packet (phase b)).testBit i.toNat else east i

theorem mounted (w : Word) (east : Row) (b : Bool) :
    Live (board w east b) w endRow (phase b) := by
  refine ⟨fun i l => if_pos l,?_⟩
  intro i l
  rw [board,if_neg (by omega),if_pos (by omega),show (0+(i:Int)).toNat=i by omega]

theorem input (w : Word) (east : Row) (b : Bool) : board w east b 7=b :=
  packetBit (mounted ..)

theorem shared (w : Word) (east : Row) (i : Int) (l : i≠7) :
    board w east false i=board w east true i := by
  unfold board
  split
  · rfl
  split
  · have e : ∀s : Fin 7, (packet (phase false)).testBit s.val=
        (packet (phase true)).testBit s.val := by decide
    exact e ⟨i.toNat,by omega⟩
  rfl

theorem finite (w : Word) (east : Row) (b : Bool) (i : Int)
    (l : i< -939-633*↑w.length) : board w east b i=Recurrent.ground (i-92) := by
  have g : Five.Dwell.Tail endRow 0 :=
    fun j a => if_pos (by omega : j< -58)
  have e := Five.Dwell.tailFrom w g
  rw [board,if_pos (by omega),e i (by omega),Five.Dwell.profile,if_pos (by omega)]

def script (a k : Nat) := span a ++ span k

theorem length (a k : Nat) : (script a k).length=10+a+k := by
  rw [script,List.length_append,span_length,span_length];omega

theorem prepared (a k : Nat) (east : Row) (b : Bool) :
    Live (stepBy (board (script a k) east b) (5+a)) (span k) endRow (phase b) :=
  carry a (mounted ..)

theorem compare (k : Nat) (h : Live x (span k ++ v) y (phase b)) :
    run x 7 0=(!b) := by
  have g : Live x (false::(bridge k ++ v)) y (phase b) := h
  rw [Rail.dark g]
  cases b <;> rfl

end Rule30.Penta.Delay
