import Rule30.TrackChimeCrankLayout

namespace Rule30.TrackChime.Crank
open Rule30.DoubleRelay.Bobbin.Track hiding frame
open Rule30.DoubleRelay.Bobbin
open Rule30.HiddenTile.Ivy.Fifo (Word)
open Rule30.Quick.Seven.Library
open Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1024
set_option maxRecDepth 6000

/-! The raw contact selects a one-cell change exactly at T.
Everything east of the incoming ray is identical until contact. -/

theorem ray (m t : Nat) (l : t≤T m) :
    Rightmost (run (install m false) t) (run (install m true) t) (↑(pin m)+↑t) := by
  rw [sameEast,←(whereAt m).1]
  exact Steer.Turn.signal (ready m) l

theorem high (m : Nat) : base m (pin m)=true := by
  have v := room m
  have l : pin m<J m := by unfold J pin;omega
  have a := alignment m
  rw [(ready m).below _ (by omega),Steer.wall,Steer.base,
    show ((↑(pin m):Int)-↑(J m))%137=58 by omega]
  decide

theorem raw (m : Nat) (b : Bool) : install m b (pin m)=b := by
  cases b
  · have r : install m false (pin m)≠install m true (pin m) := (ray m 0 (by omega)).1
    rw [sameEast,high] at r
    exact Bool.eq_false_iff.mpr r
  rw [sameEast,high]

theorem pass (m : Nat) (b : Bool) (k : Nat) (l : k<waits m) :
    (∀i : Int,↑(J m)+↑k-8≤i → run (install m b) (11*k) i=run (base m) (11*k) i) ∧
    Packet.Has (run (install m b) (11*k)) (↑(J m)+↑k) 32 (Steer.body true) ∧
    run (install m b) (11*k) (↑(J m)+↑k+1)=true :=
  Steer.Turn.outward (ready m) (!b) l

theorem contact (m : Nat) (b : Bool) :
    Steer.Present (run (install m b) (T m)) (destination m) b := by
  rw [install,T,destination,Int.natCast_add]
  simpa only [Bool.not_not] using Steer.Turn.contact (ready m) (waits m) (!b)

theorem changed (m : Nat) (b : Bool) (j : Int) :
    run (install m b) (T m) j =
      if j=↑(destination m)+1 then b else run (base m) (T m) j := by
  rw [install,T,Steer.Turn.arrived,Steer.Turn.goal,destination,Int.natCast_add,
    Bool.not_not]

theorem only (m : Nat) (j : Int) :
    run (install m false) (T m) j≠run (install m true) (T m) j ↔
      j=↑(destination m)+1 := by
  rw [changed,changed]
  split <;> simp_all

def set (x : Row) (j : Int) (b : Bool) : Row := fun k => if k=j then b else x k

theorem intervention (m : Nat) (a b : Bool) :
    set (run (install m a) (T m)) (↑(destination m)+1) b=run (install m b) (T m) := by
  funext j
  rw [set,changed,changed]
  split <;> rfl

end Rule30.TrackChime.Crank
