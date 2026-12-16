import Rule30.DoubleRelayBobbinTrackPostReaderOrder
import Rule30.TrackOriginClock

/-! Reuse the literal source unchanged on the east side, with a freely chosen power of two multiple of its moving period. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Reader
open Rotor.Front.Pair.Compass.Queue hiding pause
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open HiddenTile.Ivy.Fifo (Word)
open HiddenTile.Ivy hiding gap
open ForwardLoom.Spur
open Walker (Hands)
set_option Elab.async false
set_option maxHeartbeats 1600000

open TrackChime.Cycle (returns)
variable (p : CTS.Program) (w : Word)
def literal := (TrackOrigin.literal p).row w
def power := ((TrackOrigin.tag p w).length+2-3)+5
def exponent := power p w+24
def period := 2^exponent p w
def east (d : Nat) : Row := fun j => literal p w (j-↑d)

theorem base : (TrackOrigin.board p w).P=2^power p w := by
  change 2*2^((TrackOrigin.tag p w).length+2-3)*2^4=2^power p w
  rw [←Nat.pow_succ',←Nat.pow_add]
  rfl

theorem positive : 0<period p w := Nat.two_pow_pos _

theorem scale : 16777216≤period p w :=
  Nat.pow_le_pow_right (n:=2) (by decide) (show 24≤exponent p w by unfold exponent;omega)

theorem bigger : period p w=(TrackOrigin.board p w).P*16777216 := by
  rw [base,period,exponent,Nat.pow_add]

theorem plain : ∀j≥(0:Int),Ruler.frame (literal p w) (TrackOrigin.board p w).P j=literal p w j := by
  have g : literal p w=(TrackOrigin.board p w).e.seed := TrackOrigin.literalRow p w
  rw [g]
  exact returns _ (TrackOrigin.board p w).e.ready _

theorem header {x : Row} {d : Nat} (a : ∀j≥(d:Int),x j=east p w d j) {z : Nat}
    (b : ∀j≥(0:Int),Ruler.frame (literal p w) z j=literal p w j) :
    ∀j≥(d:Int),Ruler.frame x z j=x j := by
  have e : ∀j≥(d:Int),x j=HiddenTile.Fir.view (literal p w) (-↑d) j := by
    intro j l
    rw [a _ l,east,HiddenTile.Fir.view]
    congr 1;omega
  intro j l
  rw [Ruler.same e _ _ l,Ruler.frame,HiddenTile.Fir.view_run,HiddenTile.Fir.view,
    show -(↑d:Int)+(j+↑z)=j-↑d+↑z by omega,a j l]
  exact b _ (by omega)

theorem periodic (d : Nat) :
    ∀j≥(d:Int),Ruler.frame (east p w d) (period p w) j=east p w d j := by
  rw [bigger]
  exact header p w (fun _ _ => rfl) (returns _ (plain p w) _)

theorem blank (d : Nat) (j : Int)
    (l : ↑(TrackOrigin.tag p w).length+1+↑d<j) : east p w d j=false := by
  rw [east,literal,TrackOrigin.literalRow]
  exact TrackOrigin.tail _ _ _ (by omega)

end Rule30.DoubleRelay.Bobbin.Track.Post.Reader
