import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunnerCheckerDetect
import Rule30.CouplerStripeSelectBankVoteFlowBound

/-! Match the alternating trits at the end of the charge converter
to an arbitrary register controller with a permanent high at ray
zero. The whole western half of the register machine runs until
the computed contact. The only preparation is one local step. -/
namespace Rule30.Succinct.Charge.Check
open LampStop.Carrier29.Rim.Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner.Product.Checker hiding right
open ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Growth (triple)
open Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle (trit)
open WriteChain.Select.Bank.Vote hiding seed
open WriteChain.Switch.Register (right start advance add)
set_option Elab.async false
set_option maxHeartbeats 3400000
set_option maxRecDepth 4100
attribute [local irreducible] Rule30.run right

def load (y : Row) (i : Nat) := right y 1 (-2-↑i)
def coupled (w : List Bool) (y : Row) (b : Bool) := seed w (load y) b

variable {x y : Row} {w : List Bool} {b : Bool} {t : Nat}

theorem localLoad (y : Row) (i : Nat) :
    load y i=localRule (y (-2-↑i)) (y (-1-↑i)) (y (-↑i)) := by
  rw [load,advance,start,show (-2-↑i:Int)+1= -1-↑i by omega,
    show (-2-↑i:Int)+2= -↑i by omega]
  rfl

theorem west (w : List Bool) (y : Row) (b : Bool) (i : Int) (l : i≤ -2) :
    coupled w y b (i-2019)=right y 1 i := by
  rw [coupled,seed,if_pos (by omega),load,
    show (-2-↑(-(i-2019)-2021).toNat:Int)=i by omega]

theorem alternate (a : Flow.Beacon y 0) (f : y (-1)=false) (t : Nat) :
    right y (1+t) (-1)=decide (t%2=0) := by
  have g (s : Nat) : right y (s+1) (-1)= !right y s (-1) := by
    rw [advance,show (-1:Int)+1=0 by decide,a s,Bool.true_or,Bool.xor_true]
  induction t with
  | zero => rw [Nat.add_zero,g 0,start,f];rfl
  | succ t ih =>
    rw [←Nat.add_assoc,g,ih]
    by_cases c : t%2=0
    · rw [decide_eq_true c,decide_eq_false (by omega)];rfl
    rw [decide_eq_false c,decide_eq_true (by omega)];rfl

theorem wire (h : trit x 2021 t=turn t) :
    right x t (-2020)=decide (t%2=0) ∧ (right x t (-2020) || right x t (-2019))=true := by
  have eq : right x t=Ruler.frame x t := by unfold right; rfl
  rw [Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.trit,←eq] at h
  change triple (right x t (-2019)) (right x t (-2020))=turn t at h
  cases u : right x t (-2020) <;> cases v : right x t (-2019) <;>
    rw [u,v,turn] at h <;> split at h <;>
    first | contradiction | simp_all

theorem history (a : Flow.Beacon y 0) (f : y (-1)=false)
    (l : b=false ∨ t≤total w) (i : Int) (e : i≤ -2) :
    right (coupled w y b) t (i-2019)=right y (1+t) i := by
  induction t generalizing i with
  | zero => rw [start,Nat.add_zero];exact west _ _ _ _ e
  | succ t ih =>
    have r : b=false ∨ t≤total w := Or.imp_right (fun z => Nat.le_of_succ_le z) l
    have h : trit (coupled w y b) 2021 t=turn t := by
      cases b
      · exact silent _ _ _
      exact before _ _ (by simp at l;omega)
    obtain ⟨u,v⟩ := wire h
    rw [←Nat.add_assoc,advance,advance,ih r i e,
      show i-2019+1=(i+1)-2019 by omega,show i-2019+2=(i+2)-2019 by omega]
    by_cases z : i= -2
    · subst i
      rw [show (-2:Int)+2=0 by decide,a,Bool.or_true]
      exact congrArg (fun b => right y (1+t) (-2) ^^ b) v
    rw [ih r (i+1) (by omega)]
    by_cases q : i= -3
    · subst i
      rw [show (-3:Int)+2= -1 by decide,show (-1:Int)-2019= -2020 by decide,u,alternate a f]
    rw [ih r (i+2) (by omega)]

end Rule30.Succinct.Charge.Check
