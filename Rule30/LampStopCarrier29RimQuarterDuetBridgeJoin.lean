import Rule30.LampStopCarrier29RimQuarterDuetBridgeNand

/-! Two ticks produce the first conjunction. The next
gate receives that result along with a second operand from farther east.
In the active case the new operand is the NOR of the next two cells,
independent of the original two inputs. The plate ahead is identical
in all cases. -/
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
open Rapid (bit)

def squeeze (s : RingScan.Tape) := Line.line [(true,false)] (preload [hot] s)
def far (x : Row) (n : Nat) := !(x (4-↑n) || x (5-↑n))

variable {x : Row} {n : Nat} {s : RingScan.Tape} {m : Bool}

theorem opening (a : West x n=squeeze s) :
    atRay x n=(true,false) ∧
    atRay (frame x 1) n=(literal x n,true) ∧ West (frame x 2) (n+2)=s := by
  obtain ⟨f,g⟩ := Line.fresh (p:=(true,false)) (f:=[]) (s:=preload [hot] s) a
  have v : atRay (frame x 1) n=(literal x n,true) := by
    rw [Tap.step,f,literal,Rapid.bit,Quad.Pulse.Beat.Toggle.trit,Ruler.origin]
    cases x (1-↑n) <;> cases x (2-↑n) <;> rfl
  have e : Shows (frame x 1) (n+2) [hot] := by
    intro i l
    have z : i=0 := by simp at l;omega
    subst i
    rw [Line.output,v,List.getElem_cons_zero]
    rfl
  have y := Rearm.release (s:=s) (by omega) e g
  rw [←Ruler.add] at y
  exact ⟨f,v,y⟩

theorem conjunction (a : West x n=squeeze s) :
    bit (frame x 2) (n+2)=(bit x n && other x n) ∧ West (frame x 2) (n+2)=s := by
  obtain ⟨_,v,w⟩ := opening a
  have e : bit (frame x 1) n=(bit x n ^^ other x n) := by
    rw [Rapid.bit,Rapid.bit,other,Three.drift x 0,Ruler.origin,
      show 1-↑n+1=(2-↑n:Int) by omega,show 1-↑n+2=(3-↑n:Int) by omega]
  refine ⟨?_,w⟩
  rw [Rapid.bit,show 1-↑(n+2:Nat)=(-↑(n+1:Nat):Int) by omega]
  change (atRay (frame x (1+1)) n).2=_
  rw [Ruler.add,Tap.step,v,Tap.tick,Rapid.reads,e]
  unfold literal Rapid.bit other
  cases x (1-↑n) <;> cases x (2-↑n) <;> cases x (3-↑n) <;> rfl

theorem passes (a : West x n=squeeze s)
    (b : bit x n=true) (d : x (2-↑n)=true) (e : x (3-↑n)=true) :
    other (frame x 2) (n+2)=far x n := by
  have t : x (-↑n)=true := congrArg Prod.fst (opening a).1
  unfold Rapid.bit at b
  rw [other,show 2-↑(n+2:Nat)=(-↑n:Int) by omega,
    show 3-↑(n+2:Nat)=(1-↑n:Int) by omega,Three.drift x 1,Three.drift x 1,
    show -↑n+1=(1-↑n:Int) by omega,show -↑n+2=(2-↑n:Int) by omega,
    show 1-↑n+1=(2-↑n:Int) by omega,show 1-↑n+2=(3-↑n:Int) by omega]
  simp only [Three.drift x 0,Ruler.origin,show -↑n+1=(1-↑n:Int) by omega,
    show -↑n+2=(2-↑n:Int) by omega,show 1-↑n+1=(2-↑n:Int) by omega,
    show 1-↑n+2=(3-↑n:Int) by omega,show 2-↑n+1=(3-↑n:Int) by omega,
    show 2-↑n+2=(4-↑n:Int) by omega,show 3-↑n+1=(4-↑n:Int) by omega,
    show 3-↑n+2=(5-↑n:Int) by omega,t,b,d,e]
  simp [far]

theorem combine (a : West x n=squeeze (gate m s)) (d : x (2-↑n)=x (3-↑n)) :
    let y := frame x 2
    let b := bit x n && x (2-↑n)
    bit y (n+2)=b ∧
    (b=true → other y (n+2)=far x n) ∧
    bit (frame x 6) (n+8)=answer m b (far x n) ∧ West (frame x 6) (n+8)=s := by
  obtain ⟨v,w⟩ := conjunction a
  simp only [other,←d,Bool.or_self] at v
  have u : (bit x n && x (2-↑n))=true → other (frame x 2) (n+2)=far x n := by
    intro l
    obtain ⟨g,h⟩ := Bool.and_eq_true_iff.mp l
    exact passes a g h (d.symm.trans h)
  obtain ⟨f,z⟩ := gateStep w
  rw [←Ruler.add,v] at f
  rw [←Ruler.add] at z
  refine ⟨v,u,f.trans ?_,z⟩
  cases l : bit x n && x (2-↑n)
  · rfl
  rw [u l]

theorem nandThree (a : West x n=squeeze (gate false s)) (d : x (2-↑n)=x (3-↑n))
    (e : x (5-↑n)=false) :
    bit (frame x 6) (n+8)=(!(x (1-↑n) && x (2-↑n) && !x (4-↑n))) ∧
    West (frame x 6) (n+8)=s := by
  simpa [answer,far,Rapid.bit,e] using (combine a d).2.2

end Adjust.Quarter.Duet.Bridge.Binary
end Rule30.LampStop.Carrier29.Rim
