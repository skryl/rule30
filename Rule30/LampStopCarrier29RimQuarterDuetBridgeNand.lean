import Rule30.LampStopCarrier29RimQuarterDuetBridgeFast

/-! A generated literal and a second generated raw bit meet
on the first tick. Three more ticks compute NAND or AND. The right input
is an OR of two adjacent sites, so one zero spacer gives two independent
ordinary cell inputs. All other eastern sites are free. -/
namespace Rule30.LampStop.Carrier29.Rim
open RingScan Carry
open Ruler (frame)
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel
open Grid.Revisit.Visit
open Quad.Pulse.Beat.Toggle (trit Shows)
open Quad.Pulse.Beat.Toggle.Meet

set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 110000000
set_option exponentiation.threshold 2048

namespace Adjust.Quarter.Duet.Bridge.Binary
open Rearm (West preload)
open Tap (atRay)

def other (x : Row) (n : Nat) := x (2-↑n) || x (3-↑n)
def literal (x : Row) (n : Nat) := !(Rapid.bit x n || x (2-↑n))
def answer (m b d : Bool) := (!(b && d)) ^^ m
def tail (m : Bool) (s : RingScan.Tape) := Line.line [(false,true),(false,m)] s
def gate (m : Bool) (s : RingScan.Tape) :=
  Line.line [(true,false)] (preload [hot] (tail m s))

variable {x : Row} {n : Nat} {s : RingScan.Tape} {m b : Bool}

theorem fit {p : Tap.Digit} {ps : Line.Program} (e : atRay x n=p)
    (f : West x (n+2)=preload [Line.emit p] (Line.line ps s)) :
    West x n=Line.line (p::ps) s := by
  funext i
  rw [Line.line,Rearm.prep,Rec.concat]
  by_cases k : i<2
  · rw [if_pos k,←e]
    rcases (by omega : i=0 ∨ i=1) with l|l <;> subst i
    · change (atRay x n).1=_
      generalize atRay x n=q
      rcases q with ⟨a,b⟩
      cases a <;> cases b <;> decide
    change (atRay x n).2=_
    generalize atRay x n=q
    rcases q with ⟨a,b⟩
    cases a <;> cases b <;> decide
  rw [if_neg k,←f]
  change x (-↑(n+i:Nat))=x (-↑(n+2+(i-2):Nat))
  rw [show n+2+(i-2)=n+i by omega]

theorem operand (a : West x n=gate m s) :
    Rapid.bit (frame x 1) n=(Rapid.bit x n ^^ other x n) ∧
    atRay (frame x 1) n=(literal x n,true) ∧
    West (frame x 1) n=Line.line (Rapid.block (Line.gate m (literal x n))) s := by
  obtain ⟨f,g⟩ := Line.fresh (p:=(true,false)) (f:=[])
    (s:=preload [hot] (tail m s)) a
  have v : atRay (frame x 1) n=(literal x n,true) := by
    rw [Tap.step,f,literal,Rapid.bit,Quad.Pulse.Beat.Toggle.trit,Ruler.origin]
    cases x (1-↑n) <;> cases x (2-↑n) <;> rfl
  refine ⟨?_,v,?_⟩
  · rw [Rapid.bit,Rapid.bit,other,Three.drift x 0,Ruler.origin,
      show 1-↑n+1=(2-↑n:Int) by omega,show 1-↑n+2=(3-↑n:Int) by omega]
  rw [Rapid.block,(Line.literal _ _).1,show (! (Line.gate m (literal x n)).1)=m by
      rw [Line.gate];simp]
  exact fit v g

theorem gateStep (a : West x n=gate m s) :
    Rapid.bit (frame x 4) (n+6)=answer m (Rapid.bit x n) (other x n) ∧
    West (frame x 4) (n+6)=s := by
  obtain ⟨v,_,e⟩ := operand a
  have z := Rapid.act e
  rw [←Ruler.add,v,Line.computes] at z
  refine ⟨z.1.trans ?_,z.2⟩
  unfold literal Rapid.bit other answer
  cases x (1-↑n) <;> cases x (2-↑n) <;> cases x (3-↑n) <;> rfl

theorem nand (a : West x n=gate false s) (l : x (2-↑n)=false) :
    Rapid.bit (frame x 4) (n+6)=(!(x (1-↑n) && x (3-↑n))) ∧ West (frame x 4) (n+6)=s := by
  simpa [answer,other,l,Rapid.bit] using gateStep a

end Adjust.Quarter.Duet.Bridge.Binary
end Rule30.LampStop.Carrier29.Rim
