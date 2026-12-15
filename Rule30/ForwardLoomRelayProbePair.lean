import Rule30.ForwardLoomRelayProbeRun

/-! The different launch ages do not affect the comparison.
At contact, every site except the selected tap is common to all
queue payloads for the same address and script. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.ProbePlan
open Pulse (Word)
open Focus.Path (seed)
open ForwardLoom.Switch (Tape)
open ForwardLoom.Switch.Probe (sampleRow pin view contactRow common crossing)

variable {p : CTS.Program}

def snapshot (p : CTS.Program) (ops : Tape) (j : Nat) (w : Word) :=
  sampleRow ops fun i => (seed p).row (launch j w) ((seed p).tap (j+1)+(i-pin ops))

theorem seen (s : ProbePlan p) (e : Nat) (w : Word) (h : e+s.age=launch s.address w) :
    run (s.start e) s.ticks=snapshot p s.ops s.address w := by
  dsimp only [start,ForwardLoom.Switch.Probe.line,ForwardLoom.Switch.Probe.panel,ticks,snapshot]
  rw [contactRow _ _ ((seed p).P*s.age) s.enough]
  apply congrArg (sampleRow s.ops)
  funext i
  rw [view,h]

theorem outside (p : CTS.Program) (ops : Tape) (j : Nat) (v w : Word)
    (i : Int) (h : i≠pin ops) :
    snapshot p ops j v i=snapshot p ops j w i := by
  rw [snapshot,snapshot]
  rcases Int.lt_or_gt_of_ne h with e|e
  · exact common _ _ _ i e
  rw [crossing _ _ _ (by omega),crossing _ _ _ (by omega)]
  have a (u : Word) : launch j u=2^j+2^(j+1)*(body u/2) := by
    rw [formula,Nat.mul_add,Nat.mul_one,Nat.pow_succ,Nat.mul_assoc,twice,Nat.add_comm]
  rw [a v,a w,(seed p).periodic _ _ _ _ (by omega),(seed p).periodic _ _ _ _ (by omega)]

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.ProbePlan

namespace Rule30.ForwardLoom.RelayAll.Probe
open Rotor.Front.Pair.Compass.Queue.Flare
open Relay (program)

theorem picture (w : Word) :
    opening w=ProbePlan.snapshot program (pick w).ops (Focus.address w) (unpack (writes 0 w)) := by
  rw [opening,code,ProbePlan.encoded]
  exact ProbePlan.seen _ _ _ (arrives w)

theorem exchange (u v : Word) (l : u.length=v.length) (h : commands 0 u=commands 0 v)
    (e : received u≠received v) : changed u=opening v := by
  have a := shared u v l h
  have f : (pick u).tap=(pick v).tap := by rw [ProbePlan.tap,ProbePlan.tap,a]
  have g : (pick u).sense=(pick v).sense := by
    simp only [ProbePlan.sense,pick,Focus.address,l]
  funext i
  rw [changed,Copy.flip]
  split
  · rename_i z
    rw [z]
    rw [received,received,f,g] at e
    rw [f]
    exact Bool.eq_not_of_ne (show opening v (pick v).tap≠opening u (pick v).tap by
      intro r
      rw [r] at e
      contradiction) |>.symm
  rename_i z
  rw [picture,picture,a,show Focus.address u=Focus.address v by rw [Focus.address,Focus.address,l]]
  exact ProbePlan.outside _ _ _ _ _ i (by rw [f] at z;exact z)

def twin (b : Bool) (w : Word) : Word := b::false::(!b)::w

theorem paired (w : Word) :
    (pick (twin true w)).ops=(pick (twin false w)).ops ∧
      received (twin true w)=true ∧ received (twin false w)=false ∧
      changed (twin true w)=opening (twin false w) := by
  have a : received (twin true w)=true := by rw [bit];rfl
  have b : received (twin false w)=false := by rw [bit];rfl
  exact ⟨shared _ _ rfl (common w),a,b,exchange _ _ rfl (common w) (by rw [a,b];decide)⟩

end Rule30.ForwardLoom.RelayAll.Probe
