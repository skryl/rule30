import Rule30.GridRevisitVisitQuadPulseBeatMeetEchoForkQuiet
import Rule30.HiddenTileFirCore

/-!
An infinite train supplied by a period-20 eastern exterior. The command sites remain ordinary independent bits at the launch boundary.
-/
namespace Rule30.Grid.Revisit.Visit
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open TwentyThree.ArrayBit.Parallel.Ripple (history)
open Arithmetic (Unitriangular Transform)
set_option maxHeartbeats 13000000
set_option maxRecDepth 8000
set_option Elab.async false

namespace Quad.Pulse.Beat.Toggle.Meet.Lane.Echo.Fork
open Twin.Stage
open Three (western)

def feed (w : Nat) (s : Tape) : Row := HiddenTile.Fir.view (board s) w
def ready (o : Op) := feed 36 (o.slot stock)

theorem wires (w : Nat) (s : Tape) : drop (western (feed w s)) w=s := by
  funext i
  change board s (↑w+ -↑(w+i:Nat))=s i
  rw [show (↑w+ -↑(w+i:Nat):Int)= -↑i by omega]
  exact congrFun (Toggle.installed s).2 i

private theorem front (w : Nat) (s : Tape) (t : Nat) :
    trit (feed w s) w t=Dispatch.wire t := by
  have h := ((Toggle.installed s).1.stays t).input
  rw [show Dispatch.wire (8+(4+t))=Dispatch.wire t by unfold Dispatch.wire;congr 1;omega] at h
  rw [trit,feed,Ruler.frame,HiddenTile.Fir.view_run,HiddenTile.Fir.view,
    show (↑w+(2-↑w+↑t):Int)=2+↑t by omega,
    Ruler.frame,HiddenTile.Fir.view_run,HiddenTile.Fir.view,
    show (↑w+(1-↑w+↑t):Int)=1+↑t by omega]
  exact h

private theorem stripSize (t : Nat) : (strip t).length=t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [historyStep,List.length_cons,ih]

theorem supply (w : Nat) (s : Tape) : Supply (feed w s) w := by
  have h (t : Nat) : Shows (feed w s) w (strip t).reverse := by
    induction t with
    | zero => intro j l;rw [List.length_reverse,stripSize] at l;omega
    | succ t ih =>
      rw [historyStep,List.reverse_cons]
      intro j l
      by_cases a : j<t
      · rw [List.getElem_append_left (by rw [List.length_reverse,stripSize];omega)]
        exact ih _ _
      rw [List.length_append,List.length_reverse,stripSize,List.length_singleton] at l
      have z : j=t := by omega
      subst j
      rw [List.getElem_append_right (by rw [List.length_reverse,stripSize];omega)]
      simp only [List.length_reverse,stripSize,Nat.sub_self,List.getElem_cons_zero]
      exact front _ _ _
  intro i
  rw [←multiple]
  exact h _

theorem literal (o : Op) :
    ready o (-42)=o.u ∧ ready o (-44)=o.v ∧ Rule30.run (ready o) 6 (-46)=o.test := by
  have d := wires 36 (o.slot stock)
  obtain ⟨a,b⟩ := pins (s:=o.rewards stock) (u:=o.u) (v:=o.v) d
  refine ⟨a,b,?_⟩
  have v := view (ready o) 100
  have h := (v.history (w:=36) (by decide) (u:=(stack 1).reverse) (by decide)).mpr
    (supply 36 (o.slot stock) 1)
  have f : Future _ _ (head true++digits "201220") := h
  have p : Future (crop (ready o) 100) (100+36) (head true) :=
    (Live.split (u:=(head true).reverse) (a:=digits "201220") f).1
  have g := gate (by decide) p (s:=o.rewards stock) (u:=o.u) (v:=o.v)
    ((v.tail (w:=36) (by decide)).trans d)
  have t := congrFun ((v.advance 6).tail (w:=36) (by decide)) 16
  exact t.symm.trans g

end Quad.Pulse.Beat.Toggle.Meet.Lane.Echo.Fork

end Rule30.Grid.Revisit.Visit
