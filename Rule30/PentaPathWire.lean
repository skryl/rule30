import Rule30.PentaPathMotion
import Rule30.DoubleRelayBobbinTrackRetrySparseTiming

namespace Rule30.Penta.Path
open HiddenTile.Ivy.Fifo (Word line)
open Observer (headDate headSite opened)
open DoubleRelay.Bobbin.Track
open Rotor.Front.Pair.Compass.Queue
open TrackOrigin (board)
open Ruler (frame)
set_option Elab.async false
variable {d n i j m t k r : Nat} {c p : CTS.Program} {w : Word}

def rank (n : Nat) := 3*n+1
def width (c : CTS.Program) (w : Word) :=
  (TrackOrigin.tag c w).length+2-3+5
def depth (c : CTS.Program) (w : Word) (n : Nat) :=
  (-((board c w).tap (rank n))).toNat
def exponent (c : CTS.Program) (w : Word) (n : Nat) := width c w+rank n
def quantum (c : CTS.Program) (w : Word) (n : Nat) := 2^(exponent c w n)

theorem period (c : CTS.Program) (w : Word) :
    (board c w).P=2^(width c w) := by
  change 2*2^((TrackOrigin.tag c w).length+2-3)*2^4=2^(_+5)
  rw [Nat.pow_add 2 _ 5,Nat.mul_comm 2,Nat.mul_assoc]

theorem rate (c : CTS.Program) (w : Word) (n : Nat) :
    quantum c w n=(board c w).P*2^(rank n) := by
  rw [period,quantum,exponent,Nat.pow_add]

theorem ray (c : CTS.Program) (w : Word) (n : Nat) :
    (board c w).tap (rank n)< -↑(rank n) := by
  let q := board c w
  have := (q.e.bounds (q.i+rank n)).1
  change (0:Int)-↑(q.e.distance (q.i+rank n))< -↑(rank n)
  omega

theorem deep (c : CTS.Program) (w : Word) (n : Nat) :
    rank n<depth c w n := by
  have := ray c w n
  unfold depth
  omega

theorem located (c : CTS.Program) (w : Word) (n : Nat) :
    (board c w).tap (rank n)= -↑(depth c w n) := by
  have := ray c w n
  unfold depth
  omega

theorem deeper (c : CTS.Program) (w : Word) (h : n<m) :
    depth c w n<depth c w m := by
  have z := (board c w).decreasing (show rank n<rank m by unfold rank;omega)
  rw [located,located] at z
  omega

/-- Every odd slot is high, including when the true command is low.
Every even slot is low, including when the true command is high. -/
theorem carrier (c : CTS.Program) (w : Word) (n k : Nat) :
    frame (Observer.row c w) (quantum c w n*k+1) (-↑(depth c w n))=
      decide (k%2=1) := by
  have e := (board c w).active (rank n) k
  rw [(board c w).fromSeed,located] at e
  rw [Observer.row,TrackOrigin.literalRow,rate,Nat.mul_assoc]
  exact e

def slot (p : CTS.Program) (w : Word) (n : Nat) :=
  (body (line p w n)+4)/2

theorem amount (p : CTS.Program) (w : Word) (n : Nat) :
    body (line p w n)+4=2*slot p w n := by
  unfold slot
  cases line p w n with
  | nil => rfl
  | cons b z => rw [body];omega

end Rule30.Penta.Path
