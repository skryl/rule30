import Rule30.DoubleRelayBobbinTrackPostReaderLeak

/-! Recover the entire queue without an orbit, tap phase, timing accumulator, program or starting tape. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Reader
open Rotor.Front.Pair.Compass.Queue hiding pause
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open HiddenTile.Ivy.Fifo (Word)
open HiddenTile.Ivy hiding gap
open ForwardLoom.Spur
open Walker (Hands)
set_option Elab.async false
set_option maxHeartbeats 1600000

namespace Leak

def unpack (n : Nat) : Word :=
  if _ : n=0 then [] else decide (n%8=6)::unpack (n/8)
termination_by n
decreasing_by omega

theorem inverse (v : Word) : unpack (body v)=v := by
  induction v with
  | nil => rw [body,unpack,dif_pos rfl]
  | cons b v ih =>
    rw [body,unpack,dif_neg (by omega),show (4+2*b.toNat+8*body v)/8=body v from by
      cases b <;> simp [Bool.toNat] <;> omega,ih]
    cases b <;> simp [Bool.toNat] <;> omega

def parse (q : Nat) := 2*(q-2-(if q%8<4 then 70 else 105))
def queue (P : Nat) (d : Int) (i T : Nat) (A : Int) :=
  unpack (parse (reduced P d i T A))

variable (c : Clock) {p : CTS.Program} {w : Word} (h : Live p w)
include h

theorem bodyOf (i : Nat) :
    parse (reduced c.P c.d i (tick c p w i) (pin c p w i))=body (Fifo.line p w i) := by
  rw [stripped c h,parse,TrackChime.Cycle.count]
  cases v : Fifo.line p w i with
  | nil => exact False.elim (h i v)
  | cons b u =>
    have z := Rotor.Front.Pair.Compass.Queue.twice u
    cases b <;> cases c.x (c.tap (3*i+1)) <;> simp [body,Bool.toNat] <;> split <;> omega

theorem recover (i : Nat) :
    queue c.P c.d i (tick c p w i) (pin c p w i)=Fifo.line p w i := by
  rw [queue,bodyOf _ h,inverse]

end Leak

end Rule30.DoubleRelay.Bobbin.Track.Post.Reader
