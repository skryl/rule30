import Rule30.CouplerFreshResult

/-! The archive separation argument restarts at any live Triple.
Its entire eastern continuation may be the output of an earlier read. -/
namespace Rule30.Coupler.Fresh
open Center.Reverse (word)
open MovingReel.March
open ForwardLoom.Braid (view view_run)
open Echo (Has West Segment Runs route)
open Duo (live)
open Triple (passes)
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000
set_option Elab.async false

variable {x y z p q : Row} {i j : Int} {w m n k r s t u : Nat} {a b c d e f v h : Bool}
open Archive (frame Ready alive TraceAt retained horizon)
open Archive.Socket (Shared mount warm started span fork)
open Quick.Seven.Library.Steer.Back (repair)

open Archive.Pickup (Belt turn)
open Archive (budget distinct inside advanceBy)

def splitAt (x : Row) (r s t : Nat) :=
  Shared (atAge x r) (atAge x s) t ∧ run (atAge x r) t (-1) ≠ run (atAge x s) t (-1)

theorem changes (h : Belt x a b c) (l : r<s) :
    word (atAge x r) 0 (budget (2*(s-r)))≠word (atAge x s) 0 (budget (2*(s-r))) := by
  have q := kept h r
  have e : station (atAge x r) (2*(s-r))=atAge x s := by
    rw [atAge,atAge,Echo.compose,show 2*r+2*(s-r)=2*s by omega]
  rw [←e]
  apply distinct q.1 (turn q).1 (by omega) _ (by omega)
  rw [e]
  exact (kept h s).1

theorem advance (x : Row) (r k : Nat) (i : Int) :
    atAge x (r+k) i=run (atAge x r) (52*k) (-26*↑k+i) := by
  have q : atAge x (r+k)=station (atAge x r) (2*k) := by
    rw [atAge,atAge,Echo.compose,show 2*(r+k)=2*r+2*k by omega]
  rw [q,station,view,show 26*(2*k)=52*k by omega,
    show position (2*k)= -26*↑k by unfold position;omega]

theorem eventually (h : Belt x a b c) (o : r<s) :
    ∃t≤horizon (-1) (s-r),splitAt x r s t := by
  have w (j : Int) (v : j<0) : atAge x r j=atAge x s j := by
    rw [(kept h r).1 j v,(kept h s).1 j v]
  have q (n : Nat) (d : ¬∃i≤n,splitAt x r s i) :
      ∀i≤n,run (atAge x r) i (-1)=run (atAge x s) i (-1) := by
    induction n with
    | zero =>
      intro i g
      exact Classical.byContradiction (fun e=>d ⟨i,g,⟨w,fun _ l=>by omega⟩,e⟩)
    | succ n ih =>
      have u := ih (fun ⟨j,l,z⟩=>d ⟨j,by omega,z⟩)
      intro i g
      exact Classical.byContradiction (fun e=>d ⟨i,g,⟨w,fun j l=>u j (by omega)⟩,e⟩)
  apply Classical.byContradiction
  intro d
  let m := advanceBy (-1) (s-r)
  have f := changes h (r:=r+m) (s:=s+m) (by omega)
  rw [show s+m-(r+m)=s-r by omega] at f
  apply f
  apply Center.words_equal
  intro j u
  rw [advance,advance]
  exact retained (fun _ l=>w _ (by omega)) (q _ d) _ (by unfold m advanceBy;omega)

theorem choice (h : Belt x a b c) (k w : Nat) :
    ∃r s t,k≤r ∧ r<s ∧ s≤k+2^w ∧
    (∀j<↑w,atAge x r j=atAge x s j) ∧ w<t ∧ t≤horizon (-1) (s-r) ∧ splitAt x r s t := by
  obtain ⟨u,v,l,g,z⟩ := Cascade.duplicate (2^w)
    (fun i=>word (atAge x (k+i)) 0 w) (fun _=>Center.Reverse.short ..)
  have o : k+u<k+v := by omega
  have m (j : Int) (d : j<↑w) : atAge x (k+u) j=atAge x (k+v) j := by
    by_cases q : j<0
    · rw [(kept h _).1 j q,(kept h _).1 j q]
    simpa using inside (i:=j) z (by omega) d
  obtain ⟨t,d,q⟩ := eventually h o
  have p : w<t := by
    by_cases l : w<t
    · exact l
    exact (q.2 (light_cone (fun j _ y=>m j (by omega)))).elim
  exact ⟨_,_,t,by omega,o,by omega,m,p,d,q⟩

end Rule30.Coupler.Fresh
