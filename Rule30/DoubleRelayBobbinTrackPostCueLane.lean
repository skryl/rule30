import Rule30.DoubleRelayBobbinTrackPostSeamPulse
import Rule30.DoubleRelayBobbinTrackPostPureBand

/-! Western observation of any intermediate tick of a lane.
An arbitrary change beyond the eastern register is allowed. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Cue
open TrackChime
open TrackChime.Courier
open TagRelay TagRelay.Apex
open HiddenTile.Fir (view)
open HiddenTile.Holly.Home.Sixteen (Nibble)
open HiddenTile.Holly.Home.Sixteen renaming Ready → Armed
open Routing.Op (LeftEq)

set_option Elab.async false
set_option maxHeartbeats 700000
set_option maxRecDepth 1800

variable {x y w : Row} {i : Nibble} {t n : Nat} {j : Int}

theorem lower (a : Corridor x n i) (b : Corridor y n i) (e : LeftEq x y)
    (l : t≤plan.date n) (r : j<plan.rail n) : Ruler.frame x t j=Ruler.frame y t j := by
  induction t generalizing j with
  | zero =>
    rw [Ruler.origin,Ruler.origin]
    apply e
    change j< -1736-9*(n:Int) at r
    omega
  | succ t ih =>
    by_cases h : plan.rail n-2≤j
    · rw [a.sent.fence l h r,b.sent.fence l h r]
    rw [Ruler.add,Ruler.add y,Rotor.tick,Rotor.tick,
      ih (by omega) (by omega),ih (by omega) (by omega),ih (by omega) (by omega)]

theorem farWest (a : Corridor x n i) (b : Corridor y n i) (e : LeftEq x y)
    (l : t≤plan.date n) (r : j≤ -239) : run x t j=run y t j := by
  by_cases f : plan.rail n-2≤j-↑t
  · rw [a.hears f r,b.hears f r]
  have p := lower a b e l (j:=j-↑t) (by omega)
  rwa [Ruler.frame,Ruler.frame,Int.sub_add_cancel] at p

theorem entered (a : Armed x (route reader n w) i) (b : Armed y (route reader n w) i)
    (h : 148≤n) (r : j<↑n-881) :
    run x (2162+10*n) j=run y (2162+10*n) j := by
  have z : LeftEq (Apex.start x) (Apex.start y) :=
    (launch a).1.trans (launch b).1.symm
  have p := lower (routed a h) (routed b h) z (t:=1500+10*n) (by exact Nat.le_refl _)
    (j:=j+645-↑(1500+10*n:Nat)) (by change _< -1736-9*(n:Int);omega)
  rw [Ruler.frame,Ruler.frame,Int.sub_add_cancel,Apex.start,Apex.start,HiddenTile.Fir.view_run,
    HiddenTile.Fir.view_run,view,view,←run_add,←run_add,
    show 662+(1500+10*n)=2162+10*n by omega,show (-645:Int)+(j+645)=j by omega] at p
  exact p

theorem lane (a : Armed x (route reader n w) i) (b : Armed y (route reader n w) i)
    (h : 148≤n) (l : t≤2162+10*n) (r : j≤ -884) : run x t j=run y t j := by
  by_cases u : t<662
  · exact light_cone fun v _ f => (a.base _ (by omega)).trans (b.base _ (by omega)).symm
  have z : LeftEq (Apex.start x) (Apex.start y) :=
    (launch a).1.trans (launch b).1.symm
  have p := farWest (routed a h) (routed b h) z (t:=t-662)
    (by change _≤1500+10*n;omega) (j:=j+645) (by omega)
  rw [Apex.start,Apex.start,HiddenTile.Fir.view_run,HiddenTile.Fir.view_run,
    view,view,←run_add,←run_add,show 662+(t-662)=t by omega,
    show (-645:Int)+(j+645)=j by omega] at p
  exact p

end Rule30.DoubleRelay.Bobbin.Track.Post.Cue
