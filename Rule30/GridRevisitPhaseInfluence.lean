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

private theorem reached {d k : Nat} (q : k≤d)
    (h : ∀i,i<Dock.port d → run x (d-k) i=Dock.terminal d i) (s : Nat) :
    detector.fires (run x s) ↔ s+k=Dock.date d ∧ run x (d-k) (Dock.port d)=false := by
  let b := run x (d-k) (Dock.port d)
  have v : Turn.State (run x (d-k)) (Dock.size d) b [Dock.invert] := ⟨rfl,h⟩
  have z := v.next
  have w : ∀i,i<Turn.port (Dock.size d) →
      run x (d-k+78) i=Turn.dock (Dock.size d) i := by
    rw [run_add]
    simpa [Turn.origin,Turn.chain] using z.2
  have u : run x (d-k+78) (Turn.port (Dock.size d))=(!b) := by
    rw [run_add,←show Turn.origin (Dock.size d) [].length=Turn.port (Dock.size d) by
      simp [Turn.origin],z.1]
    simp [Dock.invert,Turn.Command.action]
  rw [←show b=run x (d-k) (Dock.port d) by rfl,show (b=false) ↔ (!b)=true by simp,←u,
      show (s+k=Dock.date d) ↔ s=Turn.report (Dock.size d) (d-k+78) by
        unfold Dock.date Turn.report;omega]
  apply Turn.alarm _ (by unfold Dock.size;omega)
  rw [run_add]
  exact Turn.docked w

theorem resume {d k a : Nat} (big : k≤d)
    (west : ∀i,i<Dock.seam d → x i=Dock.receiver p d i)
    (g : ∀i,i<d → Border (frame x i) (Dock.seam d) (p+i))
    (before : ∀i,i<Dock.seam d+↑k → y i=run x k i)
    (w : ∀i,i<a → Border (frame y i) (Dock.seam d+↑k) (p+k+i))
    (m : State.low.On (frame y a) (Dock.seam d+↑k))
    (lo : d≤a+k) (align : (p+d)%34=18) (s : Nat) :
    detector.fires (run y s) ↔ s+k=Dock.date d ∧ a+k=d := by
  have past := Dock.realized west g
  have old (i : Nat) (bnd : i<d-k) :
      Border (frame (run x k) i) (Dock.seam d+↑k) (p+k+i) := by
    obtain ⟨v,z,o⟩ := g (k+i) (by omega)
    refine ⟨v,fun j hj => ?_,by rw [Nat.add_assoc];exact o⟩
    have h := z j hj
    rw [frame,run_add,show Dock.seam d+↑j+↑(k+i:Nat)=Dock.seam d+↑k+↑j+↑i by omega] at h
    exact h
  have equal := stable before (fun i hi => w i (by omega)) old
  have terminal : ∀i,i<Dock.port d → run y (d-k) i=Dock.terminal d i := by
    intro i hi
    have u := equal (i-↑(d-k:Nat)) (by unfold Dock.seam;omega)
    rw [frame,frame,Int.sub_add_cancel,←run_add,show k+(d-k)=d by omega] at u
    exact u.trans (past i hi)
  rw [reached big terminal]
  have obs : Dock.seam d+↑k+↑(d-k:Nat)=Dock.port d := by unfold Dock.seam;omega
  by_cases hit : a+k=d
  · have h := m 0 (by decide)
    rw [Int.natCast_zero,Int.add_zero,frame,show a=d-k by omega,obs] at h
    have good : run y (d-k) (Dock.port d)=false := h
    simp [hit,good]
  obtain ⟨v,z,o⟩ := (w (d-k) (by omega)).small
  have h := z 0 (by decide)
  rw [Int.natCast_zero,Int.add_zero,frame,obs] at h
  rw [pair,show (p+k+(d-k))%34=18 by omega] at o
  have v1 := (by decide : ∀v : Fin 4,eff v.val=3 → v.val.testBit 0=true) v o
  simp [h,v1,hit]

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
  have before : ∀i,i<z → edited a b c f ss d i=run (row a b c f ss) 155 i := by
    intro i hi
    rw [edited,Relay.put,if_neg (by unfold z r site shift edge at *;omega)]
  rw [resume big (west a b c f ss) (fun i h => g i (by omega)) before w m lo
        (by unfold phase r time;omega),k]
  rfl

end Rule30.Grid.Revisit.PhaseCounter.Sentry
