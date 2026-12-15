import Rule30.CompassQueueFlareProbeClock

/-! Exchange an actual head bit. At the launch time the two
complete reporting rows differ at exactly the probed cell. -/
namespace Rule30.ForwardLoom.Switch.Probe
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open Focus (age)

variable (w : Tape) (q : Clock) (e n k : Nat)

def line := panel w (q.P*n) (age q e) k

theorem view (i : Int) : run (feed w (q.P*n) (age q e) k) (q.P*n) i=
    q.row (e+n) (q.tap k+(i-pin w)) := by
  rw [nativeRay,←Focus.aged,Clock.row,Ruler.frame,shift,Focus.location]
  change run (age q e).x (q.P*n) (i+(q.tap k-origin w (q.P*n)))=
    run (age q e).x (q.P*n) (q.tap k+(i-pin w)+↑(q.P*n:Nat))
  congr 1
  unfold origin
  omega

theorem real :
    run (line w q e n k) (q.P*n) (pin w)=q.row (e+n) (q.tap k) := by
  rw [line,panel,contacted,view,Int.sub_self,Int.add_zero]

theorem exchange (g : Enough w (q.P*n)) :
    Copy.flip (run (line w q e n k) (q.P*n)) (pin w)=
      run (line w q (e+2^k) n k) (q.P*n) := by
  rw [line,line,panel,panel,contactRow _ _ _ g,contactRow _ _ _ g]
  apply flip
  have h := q.front (e+n) k
  constructor
  · rw [view,view,Int.sub_self,Int.add_zero,show e+2^k+n=e+n+2^k by omega]
    exact h.1
  intro i hi
  rw [view,view,show e+2^k+n=e+n+2^k by omega]
  exact h.2 _ (by omega)

end Rule30.ForwardLoom.Switch.Probe
