import Rule30.BobbinLoopTouch

/-!
Suppressing the central high of Z prevents the next Y. Suppressing
the shared Y and X high prevents the next P. Changing just the last
X bit instead leads to the persistent alarm. These are separate
counterfactual trajectories at the same register.
-/
namespace Rule30.ForwardLoom.Bobbin.Loop
open HiddenTile.Ivy.Fifo (Word)
open HiddenTile.Ivy.Bud (Stored check)
open HiddenTile.Holly
open HiddenTile.Holly.Home
open HiddenTile.Holly.Home.Four
open HiddenTile.Holly.Home.Four.Station
open HiddenTile.Fir (view)
open Recurrent (frame frame_add)
open Rule30.Packet (Has evolve)
set_option Elab.async false
set_option maxRecDepth 5500
set_option maxHeartbeats 1400000

variable {x y : Row} {d : Tap} {n : Nat}

theorem Tap.resume (g : Round x d.source false y) :
    Packet (run (d.hit x) 5524) y (Station.next false d.target) := by
  have z := emit (y:=endTape false y) (routed false d.target).2 (Tap.transmit g)
  have a := Held.step (a:=afterGate false) (y:=y) z
  rw [afterAction,afterCost,if_neg (by decide),←frame_add,←frame_add,
    show 24+83+(28+289)=424 by rfl] at a
  have e : frame (view (run (d.hit x) 12) 2544) 424=run (d.hit x) 5524 := by
    funext j
    rw [frame,HiddenTile.Fir.view_run,←run_add,view]
    congr 1 <;> omega
  rw [e] at a
  exact a

theorem Tap.reset (g : Station.Ready x repeatN n d.source) :
    Station.Ready (run (d.hit x) 5524) repeatN (n+1) (Station.next false d.target) :=
  Tap.resume (d:=d) g.round

theorem Tap.change (g : Round x d.source false y) (j : Int) :
    d.hit x j≠early x j ↔ j=↑d.site := by
  rw [Tap.hit,Hub.replace]
  by_cases h : j=↑d.site
  · rw [if_pos h,h]
    cases d
    · have w := leads g
      simp only [marker,Z,List.cons.injEq] at w
      simp [Tap.site,w.2.2.1]
    · have w := (overlap g).1
      simp only [marker,Y,List.cons.injEq] at w
      simp [Tap.site,w.2.2.1]
    have w := (overlap g).2
    simp only [east,X,List.cons.injEq] at w
    simp [Tap.site,w.2.2.2.2.1]
  simp [h]

theorem muteZ (g : Station.Ready x repeatN n 1) :
    marker (early x)=Z ∧
    marker (run (early x) period)=Y ∧
    marker (run (Tap.muteZ.hit x) period)=Z := by
  have a : Station.Ready (run x period) repeatN (n+1) 0 := g.round.returns
  have z : Station.Ready (run (Tap.muteZ.hit x) 5524) repeatN (n+1) 1 :=
    Tap.reset (d:=.muteZ) g
  have e : run (early x) period=early (run x period) := by
    rw [early,early,←run_add,←run_add,Nat.add_comm]
  have f : run (Tap.muteZ.hit x) period=early (run (Tap.muteZ.hit x) 5524) := by
    rw [early,←run_add];rfl
  rw [e,f]
  exact ⟨leads g.round,(overlap a.round).1,leads z.round⟩

theorem muteX (g : Station.Ready x repeatN n 0) :
    marker (early x)=Y ∧ east (early x)=X ∧
    east (run (early x) period)=P ∧
    window (run (Tap.muteX.hit x) period)=Z++[true] := by
  have a : Station.Ready (run x period) repeatN (n+1) 3 := g.round.returns
  have z : Station.Ready (run (Tap.muteX.hit x) 5524) repeatN (n+1) 1 :=
    Tap.reset (d:=.muteX) g
  have e : run (early x) period=early (run x period) := by
    rw [early,early,←run_add,←run_add,Nat.add_comm]
  have f : run (Tap.muteX.hit x) period=early (run (Tap.muteX.hit x) 5524) := by
    rw [early,←run_add];rfl
  rw [e,f]
  exact ⟨(overlap g.round).1,(overlap g.round).2,(returns a.round).1,
    (sequence z.round).1 rfl⟩

theorem haltX (g : Station.Ready x repeatN n 0) :
    marker (Tap.haltX.hit x)=Y ∧ east (Tap.haltX.hit x)=Orbit.H ∧
    ∀ t,detector.fires (run (Tap.haltX.hit x) t) ↔ ∃ k,t=76026+period*k := by
  have u := overlap g.round
  have a := u.1
  have w := u.2
  simp only [marker,Y,List.cons.injEq] at a
  simp only [east,X,List.cons.injEq] at w
  refine ⟨?_,?_,?_⟩
  · simp [Tap.hit,Tap.site,Hub.replace,marker,Y,a.1,a.2.1,a.2.2.1,a.2.2.2.1,a.2.2.2.2.1]
  · simp [Tap.hit,Tap.site,Hub.replace,east,Orbit.H,w.1,w.2.1,w.2.2.1,w.2.2.2.1]
  have z : Station.Ready (run (Tap.haltX.hit x) 5524) repeatN (n+1) 2 :=
    Tap.reset (d:=.haltX) g
  intro t
  rw [observe z (by decide)]
  simp only [atRest,anchor,period]
  constructor
  · rintro ⟨k,l,h⟩
    exact ⟨k-1,by omega⟩
  rintro ⟨k,l⟩
  exact ⟨k+1,by omega,by omega⟩

end Rule30.ForwardLoom.Bobbin.Loop
