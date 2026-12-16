import Rule30.HiddenTileHollyApexEyeCode
import Rule30.TagRelayApexSupport

/-! A stationary receiver with an open eastern input. In phase five
the next phase is selected by the actual cells 116, 117, 118 on the
arrival row. Phase thirteen supplies its own successful sample. -/
namespace Rule30.TagRelay.Apex.Eye
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Nibble Ready)
open Rule30.Packet (Has)
open Fir (view)
open Routing.Op (LeftEq)
open Ruler (frame)

def period := 12337
def issue (y : Row) := route plate 995 y
def port (x : Row) := view (run x 12112) 114
def read (p : Row) := logic (p 2) (p 3) (p 4)
def sample (x : Row) := read (port x)
def target (y : Row) := Direct.install 225 339 patch edges y
def Dock (p : Row) (y : Row) (b : Bool) :=
  LeftEq p (target y) ∧ (if b then Has p 0 5 23 else Has p 0 2 2)

variable {x y p : Row} {i : Nibble} {b : Bool}

theorem same {j : Int} (l : j<0) (h : ∀k : Int,j+12337≤k → k<0 → x k=y k) :
    issue x j=issue y j := by
  apply route_same plate 995 l
  intro u a q
  exact h _ (by change j+3043+9*↑(995:Nat)+↑(339:Nat)≤u at a;omega) q

theorem arrival (g : Ready x (issue y) i) :
    LeftEq (port x) (target y) := by
  have a := (routed (r:=plate) (n:=995) (y:=y) g (by decide)).sent
  have q := (launch (y:=plate.arm plan west 995 y) g).1
  have v := (Receiver.prepared a q (by decide) aligned).2
  have z (j : Int) : plan.port (start x) 995 plate.width j=port x (j-339) := by
    rw [Transit.Plan.port,view,frame,start,Fir.view_run,view,←run_add,port,view]
    change run x (662+11450) (-645+(-10691-339+j+11450))=run x 12112 (114+(j-339))
    congr 1;omega
  intro j h
  rw [target,Direct.install]
  split
  · have e := Receiver.install a q (by decide) (j+339)
      (by change j+339<↑(339:Nat)-2;omega)
    rw [z,Int.add_sub_cancel,Receiver.panel,if_pos (by omega)] at e
    rw [e,Receiver.bottom,Restart.under,Restart.under]
    change Restart.rewind _ _ _ (fun k => y (-225+(225-↑k-1))) _ =
      Restart.rewind _ _ _ (fun k => y (114+(-114-↑k-1))) _
    simp only [show ∀k : Nat,(-225:Int)+(225-↑k-1)=114+(-114-↑k-1) by intro;omega]
    rw [show plate.ticks=225 by rfl,show plate.clock=(fun r => edges >>> (2*r)) by rfl,
      show (↑(225:Nat)-↑(225:Nat)-(j+339)-1:Int)=↑(225:Nat)-↑(339:Nat)-↑(225:Nat)-j-1 by omega]
  have e := v (j+339).toNat (by change _<339;omega)
  rw [Int.zero_add,z,show (↑(j+339).toNat:Int)-339=j by omega] at e
  exact e.symm

private theorem atRail (x : Row) (k : Nat) :
    frame (start x) (plan.date 995) (plan.rail 995+↑k)=port x (0+↑k) := by
  rw [frame,start,Fir.view_run,view,←run_add,port,view]
  change run x (662+11450) (-645+(-10691+↑k+11450))=run x 12112 (114+(0+↑k))
  congr 1;omega

theorem docked (g : Ready x (issue y) (phase b)) : Dock (port x) y b := by
  refine ⟨arrival g,?_⟩
  have a := (routed (r:=plate) (n:=995) (y:=y) g (by decide)).sent
  cases b
  · change Has (port x) 0 2 2
    have d : plan.offset (phase false)=0 := rfl
    intro k l
    rw [←atRail]
    have e := a.last (j:=plan.rail 995+↑k) (by omega) (by omega)
    rw [d,Nat.mul_zero,Nat.add_zero] at e
    rw [e]
    exact (by decide +kernel : ∀v : Fin 2,(2:Nat).testBit v.val=
      if plan.rail 995+↑v.val=plan.rail 995+2*↑(0:Nat) then false else
        Rotor.Front.Pair.Compass.stock (plan.phase+plan.date 995) (plan.rail 995+↑v.val)) ⟨k,l⟩
  change Has (port x) 0 5 23
  have d : plan.offset (phase true)=13 := rfl
  intro k l
  rw [←atRail,a.early (by omega) (by omega) (by omega)]
  exact (by decide +kernel : ∀v : Fin 5,(23:Nat).testBit v.val=
    Rotor.Front.Pair.Compass.stock (plan.phase+plan.date 995) (plan.rail 995+↑v.val)) ⟨k,l⟩

theorem captures (h : Has p 0 2 2) :
    Has p 0 5 (packet (p 2) (p 3) (p 4)) := by
  have z : ∀a b c : Bool,
      let u := packet a b c
      u.testBit 0=false ∧ u.testBit 1=true ∧ u.testBit 2=a ∧ u.testBit 3=b ∧ u.testBit 4=c :=
    by decide
  obtain ⟨r,s,t,u,v⟩ := z (p 2) (p 3) (p 4)
  intro k l
  rcases (show k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 by omega) with rfl|rfl|rfl|rfl|rfl
  · exact r.trans (h 0 (by decide))
  · exact s.trans (h 1 (by decide))
  · exact t
  · exact u
  exact v

theorem Dock.latched (h : Dock p y true) : read p=true := by
  have a : Has p 0 5 23 := h.2
  have l : p 2=true := (a 2 (by decide)).symm
  have u : p 4=true := (a 4 (by decide)).symm
  simp [read,logic,l,u]

theorem Dock.send (h : Dock p y b) :
    Ready (view (run p 225) (-114)) y (phase (read p)) := by
  have z {v : Nat} (a : Has p 0 5 v) (u : ∃c,Valid v (read p) c) :
      Ready (view (run p 225) (-114)) y (phase (read p)) := by
    obtain ⟨c,d,e⟩ := u
    exact Direct.transmit (t:=225) (w:=339) (z:=patch) (c:=edges)
      (width:=5) (input:=v) (extent:=HiddenTile.Holly.Home.Sixteen.span (phase (read p)))
      (output:=HiddenTile.Holly.Home.Sixteen.code (phase (read p))) ⟨h.1,a⟩ d e
  cases b
  · exact z (captures h.2) (checked _ _ _)
  exact z (v:=23) h.2 (by rw [h.latched];exact locked)

theorem returned (g : Ready x (issue y) (phase b)) :
    Ready (run x period) y (phase (sample x)) := by
  have a := (docked g).send
  have e : view (run (port x) 225) (-114)=run x period := by
    funext j
    rw [port,Fir.view_run,view,view,←run_add]
    congr 1;omega
  rwa [e] at a

end Rule30.TagRelay.Apex.Eye
