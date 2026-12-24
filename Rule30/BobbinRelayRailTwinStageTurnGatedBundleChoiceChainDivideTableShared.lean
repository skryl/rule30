import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainDivideTableRun

/-!
Expose both output registers on a single row. The front is unary.
The rear uses one fixed pin for each state up to the chosen ceiling.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Divide

namespace Table

variable {n B i j r h : Nat} {f : Tape → Tape}

def showAt (f : Tape → Tape) (n h : Nat) := Divide.row f n h h
def mark (x : Row) (B h r : Nat) :=
  let u := countTime B h 0 r
  Rule30.run x u (↑u+↑(span (h+1)*h : Nat)+408)

theorem front (p : Supports f n B i j) (h : Nat) (l : r≤i) :
    mark (showAt f n h) B h r=(r != i) := by
  have g := p (Divide.tail h h)
  have pos := g.size
  have y := Divide.sight f n h 0 h (28+15*(B+r)) (n-1)
    (by simp [edge];omega)
  have u := forward_sample (n:=n-1) (r:=B+r) (a:=B+i)
    (x:=steps (f (Divide.tail h h)) 28)
    (by rw [show n-1+1=n by omega];exact g.ends.front) (by omega)
  rw [run_eq,←steps_add] at u
  dsimp only [edge,Nat.mul_zero,Nat.add_zero,Nat.zero_add,Divide.build] at y
  rw [Nat.zero_add,show (↑(28+15*(B+r)+lag h*h : Nat):Int)+↑n+
      ↑(span (h+1)*h : Nat)+407-↑(n-1 : Nat)=
      ↑(28+15*(B+r)+lag h*h : Nat)+↑(span (h+1)*h : Nat)+408 by omega] at y
  change Rule30.run (Divide.row f n h h) (28+15*(B+r)+lag h*h)
    (↑(28+15*(B+r)+lag h*h : Nat)+↑(span (h+1)*h : Nat)+408)=_
  rw [y,u]
  by_cases t : r=i
  · simp [t]
  rw [bne_iff_ne.mpr t]
  exact bne_iff_ne.mpr (by omega)

theorem selectedPin (p : Supports f n B i j) (l : r≤h) :
    pin (showAt f n h) h (h-r)=true ↔ j=r := by
  have g := cycle p h r (Divide.tail h (h-r))
  have e := (Double.contact (Double.runs g.ends.back g.fixed) g.supply).2.2
  have y := Divide.sight f n h r (h-r) 1 (edge n h r+130) (by omega)
  dsimp only at y
  rw [show r+(h-r)=h by omega,
    show (↑(1+lag h*(h-r) : Nat):Int)+↑(edge n h r)+↑(span (h+1)*(h-r) : Nat)+407-
      ↑(edge n h r+130 : Nat)=↑(1+lag h*(h-r) : Nat)+↑(span (h+1)*(h-r) : Nat)+277
      by omega] at y
  rw [showAt,pin,pinTime,y,e,beq_iff_eq]
  have t := wheel j 0 l
  rw [Nat.zero_add,rear] at t
  exact t

theorem shared (p : Supports f n B i j) (h : Nat) :
    let x := showAt f n h
    (∀m b,x (-↑(1543+1687*m+b : Nat))=Repeat.unscan Double.phase material b) ∧
    (∀z>↑(edge n h h+407 : Nat),x z=false) ∧
    (∀r≤i,mark x B h r=(r != i)) ∧
    (∀r≤h,pin x h (h-r)=true ↔ j=r) := by
  have g := cycle p h h (layout material)
  refine ⟨Choice.common g,?_,fun _ l => front p h l,fun _ l => selectedPin p l⟩
  intro z l
  rw [showAt,Divide.row,Double.config,RingScan.row,if_pos (by omega)]

end Table

end Divide

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
