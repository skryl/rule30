import Rule30.DoubleRelayBobbinTrackPostBeamSwitch
import Rule30.PentaPathEmission

/-! Apply the public windows to the literal Penta row. The period
and the upper bound for passing a command need no tap measurement. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Beam
open Latch.Duo.East.Blank (Holds bar)
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass.Queue (bounded body)
open Penta.Observer (row bit headDate headSite)
open Penta.Path (rank depth quantum slot)
open TrackOrigin (board)
set_option Elab.async false
set_option maxHeartbeats 1200000

variable (c p : CTS.Program) (w : Word) (i : Nat)

theorem edge : Center.Edge (row c w) 0 := by
  rw [row,TrackOrigin.literalRow]
  exact (TrackOrigin.ready c w).1

theorem returns : Holds (row c w) 0 (quantum c w i) := by
  rw [Penta.Path.rate,row,TrackOrigin.literalRow]
  exact ((show Holds (board c w).e.seed 0 (board c w).e.period from (board c w).e.ready).turns (2^(board c w).i)).turns (2^rank i)

theorem radius : 3*i+5<depth c w i ∧ depth c w i<2*quantum c w i := by
  let q := board c w
  let s := q.e.distance (q.i+rank i)
  obtain ⟨a,b⟩ := q.e.bounds (q.i+rank i)
  have e := Penta.Path.located c w i
  change (0:Int)-↑s= -↑(depth c w i) at e
  change 4+rank i<s at a
  change s<2*(q.e.period*2^(q.i+rank i)) at b
  rw [Nat.pow_add,←Nat.mul_assoc q.e.period] at b
  change s<2*(q.P*2^rank i) at b
  rw [Penta.Path.rate]
  unfold rank q at *
  omega

theorem minimum : 2≤quantum c w i := by
  have := radius c w i
  omega

theorem aperture : headSite c p w i=↑(headDate c p w i)-↑(depth c w i) := by
  rw [headSite,←Penta.Path.rank,Penta.Path.located]
  omega

theorem voltage (d k : Nat) (b : Bool) :
    let q := quantum c w i
    run (row c w) (date q d k b) (↑(date q d k b)-↑(depth c w i))=b := by
  let q := quantum c w i
  have u := Penta.Path.carrier c w i (b.toNat+2^width q d*k)
  have e : q*(b.toNat+2^width q d*k)+1=date q d k b := by
    rw [date,base,period,Nat.mul_add,←Nat.mul_assoc q]
    omega
  change Ruler.frame _ (q*(b.toNat+2^width q d*k)+1) _=_ at u
  rw [e,Ruler.frame,show -↑(depth c w i)+↑(date q d k b) =
    (↑(date q d k b):Int)-↑(depth c w i) by omega] at u
  refine u.trans ?_
  rw [show width q d=1+(width q d-1) by unfold width;omega,Nat.pow_add,Nat.mul_assoc]
  cases b <;> simp

def budget (p : CTS.Program) (w : Word) (i : Nat) :=
  2^(3*(w.length+i*Retry.Sparse.largest p)+3)

/-- This many periods suffice, uniformly over the input of this length. -/
theorem covers : slot p w i<budget p w i := by
  have h : (line p w i).length≤w.length+i*Retry.Sparse.largest p := Retry.Sparse.growth p w i
  have a := bounded (line p w i)
  have b := Nat.pow_le_pow_right (by decide : 0<2)
    (show 3*(line p w i).length+3≤3*(w.length+i*Retry.Sparse.largest p)+3 by omega)
  have e := Nat.two_pow_pos (3*(line p w i).length)
  rw [Nat.pow_add 2 _ 3] at b
  unfold slot budget
  omega

theorem later {k : Nat} (l : budget p w i≤k) (d : Nat) (b : Bool) :
    headDate c p w i<date (quantum c w i) d k b := by
  have pos := minimum c w i
  have u := Nat.mul_lt_mul_of_pos_left (Nat.lt_of_lt_of_le (covers p w i) l)
    (by omega : 0<quantum c w i)
  have a := Nat.mul_le_mul_right k
    (Nat.le_mul_of_pos_right (quantum c w i) (Nat.two_pow_pos (width (quantum c w i) d)))
  rw [Penta.Path.emission,date,base,period]
  omega

theorem fired {k : Nat} (l : budget p w i≤k) (d : Nat) :
    let q := quantum c w i
    let t := headDate c p w i
    let y := edit (row c w) t (depth c w i)
    ¬ heard (row c w) 0 q d k ∧ heard y t q d k := by
  have := radius c w i
  exact ⟨quiet_base (edge c w) (returns c w i) (by omega) d k,
    activate (edge c w) (returns c w i) (by omega) (by omega) (by omega) k
      (Nat.le_of_lt (later c p w i l d false)) (flip ..)⟩

end Rule30.DoubleRelay.Bobbin.Track.Post.Beam
