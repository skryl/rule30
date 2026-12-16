import Rule30.DoubleRelayBobbinTrackRetryDiagonal
import Rule30.DoubleRelayBobbinTrackRetryFlight

/-! Laboratory-coordinate westward reports at every genuine opening.
The two local knocks need no flight timer. The single-pair version
can be placed at any sufficiently large prescribed westward distance.
Both repeat indefinitely even at one fixed authenticated opening. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Retry.West
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
open Queue (Panel)
open CopperGuard (Knock)
set_option Elab.async false

def origin (q : Panel) (j r k t : Nat) := t+q.P*echo j r k

def twin (q : Panel) (j : Nat) (x : Row) (T a : Nat) :=
  Knock (run x (T+a)) (Copper.site q (j+1)+↑T) ∧
  Knock (run x (T+a)) (Copper.site q (j+2)+↑T)

def flight (q : Panel) (x : Row) (T d : Nat) :=
  Pair (run x T) (q.source-↑d+↑T) d

theorem shift (x : Row) (t i : Nat) (b : Int) :
    run (Ruler.frame x t) i b=run (run x t) i (b+↑t) := by
  have z := congrFun (Ruler.add x t i) (b-↑i)
  rw [Ruler.frame,Ruler.frame,show b-↑i+↑(t+i:Nat)=b+↑t by omega,Int.sub_add_cancel] at z
  rw [←z,run_add]

theorem knock (x : Row) (t a : Nat) (b : Int) :
    Knock (run (Ruler.frame x t) a) b ↔ Knock (run x (t+a)) (b+↑t) := by
  simp only [Knock,CopperGuard.FirstRight,run_add x t a,←run_add (Ruler.frame x t),
    ←run_add (run x t),shift,show b+1+↑t=b+↑t+1 by omega]

theorem twin_frame (q : Panel) (j : Nat) (x : Row) (T a : Nat) :
    twin q j x T a ↔ both q j (run (Ruler.frame x T) a) := by
  rw [twin,both,knock,knock]

theorem flight_frame (q : Panel) (x : Row) (T d : Nat) :
    flight q x T d ↔ Pair (Ruler.frame x T) (q.source-↑d) d :=
  (pair_frame ..).symm

variable {q : Panel} {j t : Nat} {x : Row} {w : Word}
    (h : Ruler.frame x t=q.deck j w)
include h

theorem fired (r k : Nat) :
    Ruler.frame x (origin q j r k t)=send q j r k (q.deck j w) := by
  rw [origin,Ruler.add,h];rfl

theorem lab_twin (r k a : Nat) (l : a<q.distance (j+1)/2) :
    twin q j x (origin q j (r+1) k t) a ↔ w=[] := by
  rw [twin_frame,fired h,receives _ _ _ _ _ a l]

theorem lab_flight (k d : Nat) (l : q.distance (j+2)≤2*d) :
    flight q x (origin q j (2*d) k t) d ↔ w=[] := by
  rw [flight_frame,fired h]
  exact long q j k d w l

theorem lab_diagonal (k : Nat) :
    let T := t+q.P*(2^j*(3+8*k))
    (∀u,u≤hold q j → run x (T+u) (q.tap (j+2)+↑(T+u))=true) ↔ w=[] := by
  have z := diagonal q j k w
  rw [←h,test,Queue.Panel.after,←Ruler.add,Holds] at z
  simp only [←Ruler.add] at z
  exact z

end Rule30.DoubleRelay.Bobbin.Track.Retry.West
