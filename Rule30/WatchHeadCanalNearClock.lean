import Rule30.WatchHeadCanalNear

/-! All moving Queue rays, including every selected tap,
translate with the new initial row. -/
namespace Rule30.SparseTag.Tide.Near
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Queue.Flare
open Column.Heartbeat (lost breaks pulse)
open Cable.Oscillator (count calibrated)
open Two.Feedback.Five.Watch
set_option maxRecDepth 4500
open Fast (Clock)

variable (T : Nat) (q : Clock)

theorem frameAt (x : Row) (t : Nat) (i : Int) :
    Ruler.frame (slide T x) t i=Ruler.frame x t (i+↑(saved T)) := by
  rw [Ruler.frame,moves,slide,Ruler.frame,show i+↑t+↑(saved T)=i+↑(saved T)+↑t by omega]

def retime : Clock where
  x := slide T q.x
  d := q.d-↑(saved T)
  P := q.P
  E := q.E
  B := q.B
  H := by
    intro i l
    rw [frameAt,slide]
    exact q.H _ (by omega)
  L j := by
    rw [frameAt,slide,show q.d-↑(saved T)-↑(q.B j)+↑(saved T)=q.d-↑(q.B j) by omega]
    exact q.L j

theorem programmed {p : CTS.Program} (h : q.Loaded p) :
    (retime T q).Loaded p := by
  refine Eq.trans ?_ h
  unfold Clock.table
  congr 1
  funext i
  change Ruler.frame (slide T q.x) (q.P-1) (q.d-↑(saved T)+1+↑i.val)=_
  rw [frameAt,show q.d-↑(saved T)+1+↑i.val+↑(saved T)=q.d+1+↑i.val by omega]

theorem taps (k : Nat) : (retime T q).tap k=q.tap k-↑(saved T) := by
  apply Rightmost.unique ((retime T q).change k)
  change Rightmost (Ruler.frame (slide T q.x) (q.P*2^k)) (slide T q.x) _
  constructor
  · rw [frameAt,slide,Int.sub_add_cancel]
    exact (q.change k).1
  intro i l
  rw [frameAt,slide]
  exact (q.change k).2 _ (by omega)

theorem sameInput (k t : Nat) :
    run (retime T q).x t ((retime T q).tap k+↑t)=run q.x t (q.tap k+↑t) := by
  rw [taps]
  change run (slide T q.x) t _=_
  rw [moves,slide,show q.tap k-↑(saved T)+↑t+↑(saved T)=q.tap k+↑t by omega]

end Rule30.SparseTag.Tide.Near
