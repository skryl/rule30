import Rule30.LampStopCarrier29RimQuarterDuetBridgeDelay
import Rule30.LampStopCarrier29RimQuarterDuetBridgeLiteral

/-! Three physical pairs implement OR or NOR of an arbitrary raw
cell and a single literal. Only the literal's low bit distinguishes the
two data choices. No condition is placed on any further eastern cell.
The result goes directly to another gate or to the wildcard normalizer. -/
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

namespace Adjust.Quarter.Duet.Bridge.Rapid
open Rearm (West)
open Line (Command Program line travel runCmd)

def bit (x : Row) (n : Nat) := x (1-↑n)
def block (c : Command) : Line.Program := [Line.firstPair c,(false,true),(false,!c.1)]
def compile (cs : List Command) : Line.Program := cs.flatMap block
def load (cs : List Command) (s : RingScan.Tape) := line (compile cs) s

theorem reads (x : Row) (n : Nat) : (trit x n 0).bit=bit x n := by
  rw [Quad.Pulse.Beat.Toggle.trit,Ruler.origin,bit]
  cases x (1-↑n) <;> cases x (2-↑n) <;> rfl

theorem works (c : Command) (q : Carry) :
    travel (block c) [q]=[if runCmd c q.bit then hot else warm] := by
  rcases c with ⟨r,s⟩
  cases r <;> cases s <;> cases q <;> rfl

variable {x : Row} {n : Nat} {s : RingScan.Tape} {c : Command} {cs p q : List Command}

theorem act (e : West x n=line (block c) s) :
    bit (frame x 3) (n+6)=runCmd c (bit x n) ∧ West (frame x 3) (n+6)=s := by
  have a : Shows x n [trit x n 0] := by
    intro i l
    have z : i=0 := by simp at l;omega
    subst i
    rfl
  obtain ⟨g,f⟩ := Line.reaches a e
  rw [works,reads] at g
  have t := g 0 (by simp)
  change trit (frame x 3) (n+6) 0=_ at t
  refine ⟨?_,f⟩
  rw [←reads,t,List.getElem_cons_zero]
  cases runCmd c (bit x n) <;> rfl

theorem join (p q : List Command) (s : RingScan.Tape) :
    load (p++q) s=load p (load q s) := by
  unfold load compile
  rw [List.flatMap_append,Line.append]

theorem head (e : West x n=load (c::cs) s) :
    bit (frame x 3) (n+6)=runCmd c (bit x n) ∧ West (frame x 3) (n+6)=load cs s := by
  rw [load,compile,List.flatMap_cons,Line.append] at e
  exact act e

theorem execute (e : West x n=load cs s) :
    bit (frame x (3*cs.length)) (n+6*cs.length)=Line.eval cs (bit x n) ∧
    West (frame x (3*cs.length)) (n+6*cs.length)=s := by
  induction cs generalizing x n with
  | nil => rw [List.length_nil,Nat.mul_zero,Nat.add_zero,Ruler.origin,Line.eval]
           exact ⟨rfl,e⟩
  | cons c cs ih =>
    obtain ⟨g,w⟩ := head e
    have a := ih w
    rw [g,←Ruler.add] at a
    rw [List.length_cons,Line.eval,show 3*(cs.length+1)=3+3*cs.length by omega,
      show n+6*(cs.length+1)=n+6+6*cs.length by omega]
    exact a

theorem stage (e : West x n=load (p++q) s) :
    bit (frame x (3*p.length)) (n+6*p.length)=Line.eval p (bit x n) ∧
    West (frame x (3*p.length)) (n+6*p.length)=load q s := by
  rw [join] at e
  exact execute e

theorem retune (e : West x n=load (c::cs) s) :
    bit (Sentry.flip x n) n=bit x n ∧
    West (Sentry.flip x n) n=load (Line.invert c::cs) s := by
  refine ⟨by rw [bit,bit,Sentry.flip,if_neg (by omega)],?_⟩
  funext i
  change Sentry.flip x n (-↑(n+i:Nat))=_
  have h : x (-↑(n+i:Nat))=load (c::cs) s i := congrFun e i
  rw [Sentry.flip,h,load,compile,List.flatMap_cons,Line.append,block,Line.line,Rearm.prep,Rec.concat]
  conv => rhs;rw [load,compile,List.flatMap_cons,Line.append,block,Line.line,Rearm.prep,Rec.concat]
  by_cases k : i<2
  · rw [if_pos k,if_pos k]
    rcases c with ⟨r,t⟩
    rcases (by omega : i=0 ∨ i=1) with l|l
    · subst i
      rw [if_pos (by omega)]
      cases r <;> cases t <;> rfl
    subst i
    rw [if_neg (by omega)]
    cases r <;> cases t <;> rfl
  rw [if_neg (by omega),if_neg k,if_neg k]
  rfl

theorem dispatch {mode data : Bool} (e : West x n=load (Line.gate mode data::cs) s) :
    let b := bit x n
    let y := Sentry.flip x n
    bit (frame x 3) (n+6)=((b || data) ^^ mode) ∧
    bit (frame y 3) (n+6)=((b || !data) ^^ mode) ∧
    West (frame x 3) (n+6)=load cs s ∧ West (frame y 3) (n+6)=load cs s := by
  obtain ⟨z,w⟩ := retune e
  obtain ⟨u,r⟩ := head e
  rw [Line.invertGate] at w
  obtain ⟨g,f⟩ := head w
  rw [z,Line.computes] at g
  exact ⟨u.trans (Line.computes _ _ _),g,r,f⟩

end Adjust.Quarter.Duet.Bridge.Rapid
end Rule30.LampStop.Carrier29.Rim
