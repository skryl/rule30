import Rule30.DoubleRelayBobbinTrackPostCueLane

/-! After a lane, the collector, the return and the extra
spins keep the stationary column under the same western control.
Only a finite phase word on the right is assumed. -/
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
open HiddenTile.Holly.Home.Sixteen (slide build)

variable {x y w : Row} {i : Nibble} {t n k : Nat} {j : Int}

theorem previous {s : Nat} {c : Int}
    (h : ∀j<c,run x s j=run y s j) (l : s≤t) (r : j+↑(t-s:Nat)<c) :
    run x t j=run y t j := by
  have e : t=s+(t-s) := by omega
  rw [e,run_add,run_add]
  exact light_cone (fun i _ a => h _ (by omega))

theorem landed (a : Armed x (route reader n w) i) (b : Armed y (route reader n w) i)
    (h : 148≤n) (l : t≤3782+10*n) (r : j≤ -884) (u : j+1360<↑n-881) :
    run x t j=run y t j := by
  by_cases s : t≤2162+10*n
  · exact lane a b h s r
  by_cases p : t≤3522+10*n
  · exact previous (s:=2162+10*n) (c:=↑n-881) (fun _ f=>entered a b h f)
      (by omega) (by omega)
  apply previous (s:=3522+10*n) (c:=↑n-1182) _ (by omega) (by omega)
  intro q f
  have z := ((message_at a h).1.trans (message_at b h).1.symm)
    (q-(↑n-1182)) (by omega)
  rwa [view,view,show (n:Int)-1182+(q-(↑n-1182))=q by omega] at z

theorem spins (a : Armed x (carry k w) i) (b : Armed y (carry k w) i)
    (l : t≤16*k) (r : j+7*(k:Int)< -16) : run x t j=run y t j := by
  induction k generalizing x y i t j with
  | zero =>
    rw [show t=0 by omega]
    exact (a.base j (by omega)).trans (b.base j (by omega)).symm
  | succ k ih =>
    by_cases u : t<16
    · exact light_cone (fun q _ f => (a.base q (by omega)).trans (b.base q (by omega)).symm)
    have e := ih (x:=slide x) (y:=slide y) a.spin b.spin
      (t:=t-16) (by omega) (j:=j+7) (by omega)
    rwa [slide,slide,HiddenTile.Fir.view_run,HiddenTile.Fir.view_run,view,view,
      show (-7:Int)+(j+7)=j by omega,←run_add,←run_add,show 16+(t-16)=t by omega] at e

theorem cycle (a : Armed x (route reader n (Apex.supply (carry k w))) i)
    (b : Armed y (route reader n (Apex.supply (carry k w))) i)
    (h : 148≤n) (l : t≤3782+10*n+16*k)
    (r : j≤ -884) (u : j+1360<↑n-881) (s : j-(↑n-1291)+7*k< -16) :
    run x t j=run y t j := by
  by_cases f : t≤3782+10*n
  · exact landed a b h f r u
  have e := spins (home.arrived (y:=carry k w) a h) (home.arrived (y:=carry k w) b h)
    (t:=t-(3782+10*n)) (by omega) s
  rwa [HiddenTile.Fir.view_run,HiddenTile.Fir.view_run,view,view,
    show (n:Int)-1291+(j-(↑n-1291))=j by omega,←run_add,←run_add,
    show 3782+10*n+(t-(3782+10*n))=t by omega] at e

theorem shell (a : Armed x (issue k w) i) (b : Armed y (issue k w) i)
    (h : 9≤k) (l : t≤Apex.period k) (r : j≤ -1000) :
    run x t j=run y t j := by
  exact cycle (k:=k) (w:=w) (n:=Apex.distance k) a b (far k)
    (by unfold Apex.period at l;unfold Apex.distance;omega) (by omega)
    (by unfold Apex.distance;omega) (by unfold Apex.distance;omega)

end Rule30.DoubleRelay.Bobbin.Track.Post.Cue
