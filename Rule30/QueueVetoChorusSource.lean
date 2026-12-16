import Rule30.QueueVetoChorusTape

/-! Reading in translated coordinates recovers the real hand
registers of the moving source all the way to the chosen command. -/
namespace Rule30.QueueVeto.Chorus
open Rotor.Front.Pair.Compass.Queue.Flare
open HiddenTile.Ivy.Fifo (Word line)
open TrackChime
open DoubleRelay.Bobbin.Track (Quiet.Beam)
open TagRelay TagRelay.Apex
open HiddenTile.Fir (view)
open HiddenTile.Holly.Home.Sixteen (Ready)
open Quick.Seven.Library.Steer.Back (forward predecessor repair restore)
open Beacon.Long (test count)
set_option Elab.async false
set_option maxRecDepth 6000
set_option maxHeartbeats 1700000
open Penta.Observer (hands visit)
open TrackOrigin (board)
open Penta.Chorus (rank)

variable (c p : CTS.Program) (w : Word) (n r : Nat) (e : Bool) (H : Nat)

def back := Beam.east (panel c p w n r e H) (-offset c p w n r e H)

theorem frame (l : time c p w n r e≤H) {j : Nat} (v : j≤rank n e) (u : Nat) :
    Ruler.frame (back c p w n r e H) u ((board c w).tap j)=
      Ruler.frame (Penta.Observer.row c w) u ((board c w).tap j) := by
  rw [Ruler.frame,back,Beam.translate,Int.sub_neg]
  exact retained c p w n r e H l j u v

theorem synchronized (l : time c p w n r e≤H) {m : Nat} (z : m≤n) :
    hands c p w (back c p w n r e H) m=hands c p w (Penta.Observer.row c w) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [hands,hands,ih (by omega),Penta.Observer.high,Penta.Observer.high,Penta.Observer.empty,Penta.Observer.empty]
    have a : 3*m+2≤rank n e := by unfold rank;split <;> omega
    simp only [visit,frame c p w n r e H l (j:=3*m+1) (by omega),
      frame c p w n r e H l (j:=3*m+2) a]

theorem generated (l : time c p w n r e≤H) :
    Penta.Observer.high (board c w) (back c p w n r e H)
      (hands c p w (back c p w n r e H) n) n=true ↔ (line p w n).head?=some true := by
  have a : 3*n+1≤rank n e := by unfold rank;split <;> omega
  rw [synchronized c p w n r e H l (Nat.le_refl n),Penta.Observer.high,visit,frame c p w n r e H l a]
  exact Penta.Observer.actualHead ..

theorem generatedEmpty (l : time c p w n r true≤H) (k : Nat) :
    Penta.Observer.empty (board c w) (back c p w n r true H)
      (hands c p w (back c p w n r true H) n) n k=true ↔ line p w n=[] := by
  rw [synchronized c p w n r true H l (Nat.le_refl n),Penta.Observer.empty,visit,
    frame c p w n r true H l (j:=3*n+2) (Nat.le_refl _)]
  exact Penta.Observer.actual ..

end Rule30.QueueVeto.Chorus
