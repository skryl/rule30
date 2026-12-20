import Rule30.GridRevisitPhaseBridge

/-!
Force only the controller's tick-155 report. The same common
receiver remains in place, all instructions are untouched and
the alarm follows the forced value on all subsequent ticks.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Sentry
open HiddenTile HiddenFollow.Phase
open Mux (Slot pairs passed)
open Fir (view)
open Ruler (frame)
open Register (detector)

def edited (a b c f : Bool) (ss : List Slot) (d : Bool) :=
  Relay.put (run (row a b c f ss) 155) (site ss.length) d

theorem change (a b c f : Bool) (ss : List Slot) (d : Bool) :
    edited a b c f ss d=view (Relay.put (run (board a b c f ss) 155) 0 d) (shift ss.length) := by
  funext i
  rw [edited,Relay.put,view,Relay.put,row,Fir.view_run,view,site]
  split
  · rw [if_pos (by omega)]
  rw [if_neg (by omega)]

theorem route (a b c f : Bool) (ss : List Slot) (d : Bool) :
    let y := edited a b c f ss d
    let n := ss.length
    run y 220 (site n)=(d && c) ∧
    ∃t,t+155+34*dot (pairs ss)=time n+34*n+34*(d && c && f).toNat ∧
      (∀k,k<t → Border (frame y k) (Dock.seam (time n)+155) (phase n+155+k)) ∧
      State.low.On (frame y t) (Dock.seam (time n)+155) := by
  obtain ⟨h,r⟩ := Bridge.loaded (field ss.length) a b c f (pairs ss)
  obtain ⟨q,t,e,g,z,_⟩ := Bridge.causal h r d
  rw [Mux.length] at e
  have bnd : -5287-5736*↑(pairs ss).length=edge ss.length+155 := by
    rw [Mux.length];unfold edge;omega
  rw [bnd,Mux.length,show 210+78*(2*ss.length)=phase ss.length+155 by unfold phase;omega] at g
  rw [bnd] at z
  have u : edge ss.length+155-shift ss.length=Dock.seam (time ss.length)+155 := by
    unfold shift;omega
  dsimp only
  rw [change]
  refine ⟨?_,t,by unfold time;omega,fun k l => ?_,?_⟩
  · rw [Fir.view_run,view,site,show shift ss.length+ -shift ss.length=0 by omega]
    exact q
  · have v := viewBorder (g k l) (shift ss.length)
    rw [u] at v
    exact v
  have v := viewStrip z (shift ss.length)
  rw [u] at v
  exact v

variable {x y : Row} {j : Int} {p t : Nat}

private theorem same (a : Border x j p) (b : Border y j p) :
    x j=y j ∧ (x j || x (j+1))=(y j || y (j+1)) := by
  obtain ⟨u,g,h⟩ := a.small
  obtain ⟨v,w,z⟩ := b.small
  have e := (by decide : ∀u v : Fin 4,eff u.val=eff v.val →
    u.val.testBit 0=v.val.testBit 0 ∧ (u.val.testBit 0 || u.val.testBit 1)=
      (v.val.testBit 0 || v.val.testBit 1)) u v (h.trans z.symm)
  rw [←g 0 (by decide),←w 0 (by decide),←g 1 (by decide),←w 1 (by decide),
    Int.natCast_zero,Int.add_zero,Int.natCast_one] at e
  exact e

theorem stable (u : ∀i,i<j → x i=y i)
    (g : ∀k,k<t → Border (frame x k) j (p+k))
    (h : ∀k,k<t → Border (frame y k) j (p+k)) :
    ∀i,i<j → frame x t i=frame y t i := by
  induction t with
  | zero => rw [Ruler.origin,Ruler.origin];exact u
  | succ t ih =>
    have e := ih (fun k l => g k (by omega)) (fun k l => h k (by omega))
    have z := same (g t (by omega)) (h t (by omega))
    intro i l
    rw [HiddenTile.advance,HiddenTile.advance,e _ l]
    rcases show i=j-1 ∨ i=j-2 ∨ i<j-2 by omega with rfl|rfl|q
    · rw [Int.sub_add_cancel,show j-1+2=j+1 by omega,localRule,localRule,z.2]
    · rw [e _ (by omega),Int.sub_add_cancel,z.1]
    rw [e _ (by omega),e _ (by omega)]

private theorem reached {d : Nat} (q : 155≤d)
    (h : ∀i,i<Dock.port d → run x (d-155) i=Dock.terminal d i) (s : Nat) :
    detector.fires (run x s) ↔ s+155=Dock.date d ∧ run x (d-155) (Dock.port d)=false := by
  let b := run x (d-155) (Dock.port d)
  have v : Turn.State (run x (d-155)) (Dock.size d) b [Dock.invert] := ⟨rfl,h⟩
  have z := v.next
  have w : ∀i,i<Turn.port (Dock.size d) →
      run x (d-155+78) i=Turn.dock (Dock.size d) i := by
    rw [run_add]
    simpa [Turn.origin,Turn.chain] using z.2
  have u : run x (d-155+78) (Turn.port (Dock.size d))=(!b) := by
    rw [run_add,←show Turn.origin (Dock.size d) [].length=Turn.port (Dock.size d) by
      simp [Turn.origin],z.1]
    simp [Dock.invert,Turn.Command.action]
  rw [←show b=run x (d-155) (Dock.port d) by rfl,show (b=false) ↔ (!b)=true by simp,←u,
      show (s+155=Dock.date d) ↔ s=Turn.report (Dock.size d) (d-155+78) by
        unfold Dock.date Turn.report;omega]
  apply Turn.alarm _ (by unfold Dock.size;omega)
  rw [run_add]
  exact Turn.docked w

theorem diagnostic (a b c f : Bool) (ss : List Slot) (d : Bool) (s : Nat) :
    detector.fires (run (edited a b c f ss d) s) ↔
      s+155=date ss.length ∧ accepts d c f ss=true := by
  let r := time ss.length
  let z := Dock.seam r+155
  have big : 155≤r := by unfold r time;omega
  obtain ⟨t,e,g,_⟩ := boundary a b c f ss
  have q := (earliest ss _ _ _ t e).1
  obtain ⟨_,u,l,w,m⟩ := route a b c f ss d
  obtain ⟨lo,k⟩ := earliest ss d c f (u+155) l
  have past := Dock.realized (west a b c f ss) (fun i h => g i (by omega))
  have before : ∀i,i<z → edited a b c f ss d i=run (row a b c f ss) 155 i := by
    intro i hi
    rw [edited,Relay.put,if_neg (by unfold z r site shift edge at *;omega)]
  have old (i : Nat) (bnd : i<r-155) :
      Border (frame (run (row a b c f ss) 155) i) z (phase ss.length+155+i) := by
    obtain ⟨v,y,o⟩ := g (155+i) (by unfold r at bnd;omega)
    refine ⟨v,fun j hj => ?_,by rw [Nat.add_assoc];exact o⟩
    have h := y j hj
    rw [frame,run_add,show Dock.seam (time ss.length)+↑j+↑(155+i:Nat)=z+↑j+↑i by
      unfold z r;omega] at h
    exact h
  have equal := stable before (fun i hi => w i (by unfold r at hi;omega)) old
  have a1 : ∀i,i<Dock.port r → run (edited a b c f ss d) (r-155) i=Dock.terminal r i := by
    intro i hi
    have m := equal (i-↑(r-155:Nat)) (by unfold z Dock.seam;omega)
    rw [frame,frame,Int.sub_add_cancel,←run_add,show 155+(r-155)=r by omega] at m
    exact m.trans (past i hi)
  rw [reached big a1,←k]
  have obs : z+↑(r-155:Nat)=Dock.port r := by unfold z Dock.seam;omega
  by_cases hit : u+155=time ss.length
  · have h := m 0 (by decide)
    rw [Int.natCast_zero,Int.add_zero,frame,show u=r-155 by unfold r;omega,obs] at h
    have good : run (edited a b c f ss d) (r-155) (Dock.port r)=false := h
    simp [hit,good,date]
    rfl
  obtain ⟨v,y,o⟩ := (w (r-155) (by unfold r;omega)).small
  have h := y 0 (by decide)
  rw [Int.natCast_zero,Int.add_zero,frame,obs] at h
  rw [pair,show (phase ss.length+155+(r-155))%34=18 by unfold r time phase;omega] at o
  have v1 := (by decide : ∀v : Fin 4,eff v.val=3 → v.val.testBit 0=true) v o
  simp [h,v1,hit]

end Rule30.Grid.Revisit.PhaseCounter.Sentry
