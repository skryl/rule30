import Rule30.LampStopCarrier29RimQuarterDuetBridgeFlow

/-! Each instruction reads a single literal in the first fresh pair.
The other bit of this pair stays high. Inverting the literal at dispatch
alone switches between two physical continuations of the same program.
The incoming trace and every other prepared site remain identical. -/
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

namespace Adjust.Quarter.Duet.Bridge.Line

/-- Mode zero is OR and mode one is NOR. -/
def gate (mode data : Bool) : Command := (!mode,data ^^ mode)
def invert (c : Command) : Command := (c.1,!c.2)

theorem computes (mode data b : Bool) :
    runCmd (gate mode data) b=((b || data) ^^ mode) := by
  cases mode <;> cases data <;> cases b <;> rfl

theorem literal (mode data : Bool) :
    firstPair (gate mode data)=(data,true) ∧
    block (gate mode data)=(data,true)::body mode := by
  cases mode <;> cases data <;> exact ⟨rfl,rfl⟩

theorem invertGate (mode data : Bool) : invert (gate mode data)=gate mode (!data) := by
  cases mode <;> cases data <;> rfl

variable {x : Row} {n : Nat} {s : RingScan.Tape} {b : Bool}
  {cs : List Command} {c : Command}

theorem Active.retune (h : Active x n b (load (c::cs) s)) :
    Active (Sentry.flip x n) n b (load (invert c::cs) s) := by
  refine ⟨Sentry.after h.token,?_⟩
  funext i
  change Sentry.flip x n (-↑(n+i:Nat))=_
  have e : x (-↑(n+i:Nat))=load (c::cs) s i := congrFun h.west i
  rw [Sentry.flip,e]
  by_cases k : i=0
  · subst i
    rw [if_pos (by omega),load,compile,append,block,line,Rearm.prep,Rec.concat,
      if_pos (by decide),load,compile,append,block,line,Rearm.prep,Rec.concat,if_pos (by decide)]
    rcases c with ⟨r,t⟩
    cases r <;> cases t <;> rfl
  rw [if_neg (by omega),load,compile,append,block,line,Rearm.prep,Rec.concat,
    load,compile,append,block,line,Rearm.prep,Rec.concat]
  by_cases a : i<2
  · have d : i=1 := by omega
    rw [if_pos a,if_pos a,d]
    rcases c with ⟨r,t⟩
    cases r <;> cases t <;> rfl
  rw [if_neg a,if_neg a]
  rfl

theorem Active.dispatch {mode data : Bool}
    (h : Active x n b (load (gate mode data::cs) s)) :
    Tap.atRay x n=(data,true) ∧
    Active (frame x 88) (n+176) ((b || data) ^^ mode) (load cs s) ∧
    Active (frame (Sentry.flip x n) 88) (n+176) ((b || !data) ^^ mode) (load cs s) := by
  refine ⟨h.first.1.trans (literal _ _).1,?_,?_⟩
  · rw [←computes]
    exact h.prefixRun (u:=[gate mode data]) (v:=cs)
  have q := h.retune
  rw [invertGate] at q
  rw [←computes]
  exact q.prefixRun (u:=[gate mode (!data)]) (v:=cs)

end Adjust.Quarter.Duet.Bridge.Line
end Rule30.LampStop.Carrier29.Rim
