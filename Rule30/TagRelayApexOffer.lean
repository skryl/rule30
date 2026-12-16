import Rule30.TagRelayApexOfferCode
import Rule30.HiddenTileHollyApexEyeAlarm
import Rule30.TagRelayApexSupport

/-! An open-input receiver. A waiting header is 01, a latched
header is 11. One low guard and a low first data bit distinguish
a flag with at least one high left from 0000 and 1000. The last
data bit and every cell farther east are free. The route uses the
same installation formula as HiddenTileHollyApexEye. -/
namespace Rule30.TagRelay.Apex.Offer
open Eye (phase)
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Nibble Ready)
open Rule30.Packet (Has)
open Fir (view)
open Routing.Op (LeftEq)
open Ruler (frame)

def period := 11961
def issue (y : Row) := route plate 963 y
def port (x : Row) := view (run x 11792) 82
def read (p : Row) := logic (p 2) (p 3) (p 4) (p 5)
def sample (x : Row) := read (port x)
def target (y : Row) := Direct.install 169 251 patch edges y
def Dock (p : Row) (y : Row) (b : Bool) :=
  LeftEq p (target y) ∧ p 0=b ∧ p 1=true

variable {x y p : Row} {i : Nibble} {b : Bool}

theorem same {j : Int} (l : j<0) (h : ∀k : Int,j+11961≤k → k<0 → x k=y k) :
    issue x j=issue y j := by
  apply route_same plate 963 l
  intro u a q
  exact h _ (by change j+3043+9*↑(963:Nat)+↑(251:Nat)≤u at a;omega) q

theorem arrival (g : Ready x (issue y) i) :
    LeftEq (port x) (target y) := by
  have a := (routed (r:=plate) (n:=963) (y:=y) g (by decide)).sent
  have q := (launch (y:=plate.arm plan west 963 y) g).1
  have v := (Receiver.prepared a q (by decide) aligned).2
  have z (j : Int) : plan.port (start x) 963 plate.width j=port x (j-251) := by
    rw [Transit.Plan.port,view,frame,start,Fir.view_run,view,←run_add,port,view]
    change run x (662+11130) (-645+(-10403-251+j+11130))=run x 11792 (82+(j-251))
    congr 1;omega
  intro j h
  rw [target,Direct.install]
  split
  · have e := Receiver.install a q (by decide) (j+251)
      (by change j+251<↑(251:Nat)-2;omega)
    rw [z,Int.add_sub_cancel,Receiver.panel,if_pos (by omega)] at e
    rw [e,Receiver.bottom,Restart.under,Restart.under]
    change Restart.rewind _ _ _ (fun k => y (-169+(169-↑k-1))) _ =
      Restart.rewind _ _ _ (fun k => y (82+(-82-↑k-1))) _
    simp only [show ∀k : Nat,(-169:Int)+(169-↑k-1)=82+(-82-↑k-1) by intro;omega]
    rw [show plate.ticks=169 by rfl,show plate.clock=(fun r => edges >>> (2*r)) by rfl,
      show (↑(169:Nat)-↑(169:Nat)-(j+251)-1:Int)=↑(169:Nat)-↑(251:Nat)-↑(169:Nat)-j-1 by omega]
  have e := v (j+251).toNat (by change _<251;omega)
  rw [Int.zero_add,z,show (↑(j+251).toNat:Int)-251=j by omega] at e
  exact e.symm

private theorem atRail (x : Row) (k : Nat) :
    frame (start x) (plan.date 963) (plan.rail 963+↑k)=port x (0+↑k) := by
  rw [frame,start,Fir.view_run,view,←run_add,port,view]
  change run x (662+11130) (-645+(-10403+↑k+11130))=run x 11792 (82+(0+↑k))
  congr 1;omega

theorem docked (g : Ready x (issue y) (phase b)) : Dock (port x) y b := by
  refine ⟨arrival g,?_⟩
  have a := (routed (r:=plate) (n:=963) (y:=y) g (by decide)).sent
  cases b
  · have d : plan.offset (phase false)=0 := rfl
    have h (k : Nat) (l : k<2) : port x (0+↑k)=(2:Nat).testBit k := by
      rw [←atRail]
      have e := a.last (j:=plan.rail 963+↑k) (by omega) (by omega)
      rw [d,Nat.mul_zero,Nat.add_zero] at e
      rw [e]
      exact (by decide +kernel : ∀v : Fin 2,
        (if plan.rail 963+↑v.val=plan.rail 963+2*↑(0:Nat) then false else
          Rotor.Front.Pair.Compass.stock (plan.phase+plan.date 963) (plan.rail 963+↑v.val))=
          (2:Nat).testBit v.val) ⟨k,l⟩
    exact ⟨h 0 (by decide),h 1 (by decide)⟩
  have d : plan.offset (phase true)=13 := rfl
  have h (k : Nat) (l : k<2) : port x (0+↑k)=true := by
    rw [←atRail,a.early (by omega) (by omega) (by omega)]
    exact (by decide +kernel : ∀v : Fin 2,
      Rotor.Front.Pair.Compass.stock (plan.phase+plan.date 963) (plan.rail 963+↑v.val)=true) ⟨k,l⟩
  exact ⟨h 0 (by decide),h 1 (by decide)⟩

theorem Dock.send (h : Dock p y b) :
    Ready (view (run p 169) (-82)) y (phase (b || read p)) := by
  have e : Has p 0 6 (size b (p 2) (p 3) (p 4) (p 5)) := by
    have a : ∀q g u v w : Bool,
        let n := size q g u v w
        n.testBit 0=q ∧ n.testBit 1=true ∧ n.testBit 2=g ∧
        n.testBit 3=u ∧ n.testBit 4=v ∧ n.testBit 5=w := by decide +kernel
    obtain ⟨l,r,s,t,u,v⟩ := a b (p 2) (p 3) (p 4) (p 5)
    intro j m
    rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 by omega) with
      rfl|rfl|rfl|rfl|rfl|rfl
    · exact l.trans h.2.1.symm
    · exact r.trans h.2.2.symm
    · exact s
    · exact t
    · exact u
    exact v
  obtain ⟨_,u,v⟩ := checked b (p 2) (p 3) (p 4) (p 5)
  exact Direct.transmit (t:=169) (w:=251) (z:=patch) (c:=edges)
    (width:=6) (input:=size b (p 2) (p 3) (p 4) (p 5))
    (extent:=HiddenTile.Holly.Home.Sixteen.span (phase (b || read p)))
    (output:=HiddenTile.Holly.Home.Sixteen.code (phase (b || read p))) ⟨h.1,e⟩ u v

theorem returned (g : Ready x (issue y) (phase b)) :
    Ready (run x period) y (phase (b || sample x)) := by
  have a := (docked g).send
  have e : view (run (port x) 169) (-82)=run x period := by
    funext j
    rw [port,Fir.view_run,←run_add,view,view,show (82:Int)+(-82+j)=j by omega]
    rfl
  rwa [e] at a

end Rule30.TagRelay.Apex.Offer
