import Rule30.BobbinLogicTailPrimeEpochSwitchPin
import Rule30.BobbinLogicTailPrimeEpochSwitchCrossing
import Rule30.BobbinLogicTailPrimeEpochCycleWait

/-!
A fixed physical pin launches actual write histories to every
distance, within one site. The wave records the two alternative
Rule 30 evolutions, including every ordinary intervening tick.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
namespace Field.Pair.Prime.Epoch.Half.Memory.Switch.Register.Fixed
open Grid.Revisit.Visit.Three (drift)
open WriteChain (Event Diff Path Live Arrives Wave)

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

def wave (a b : Tape) : Wave := fun c t => data false (choose a b c) t

theorem advance (a : Tape) (t j : Nat) :
    data false a (t+1) (j+2)=localRule (data false a t (j+2))
      (data false a t (j+1)) (data false a t j) := by
  rw [data,Grid.Revisit.Visit.Three.drift,localRule]
  rw [show -↑(37+(j+2):Nat)+1= -↑(37+(j+1):Nat) by omega,
    show -↑(37+(j+2):Nat)+2= -↑(37+j:Nat) by omega]
  rfl

theorem follows (a b : Tape) : WriteChain.Follows (wave a b) := fun _ _ _ => advance _ _ _

variable {s a b : Tape} {R : Nat → Nat} {d i pin cap : Nat}

theorem Literal.given (l : Literal a b pin cap) (j : Nat) (g : Diff (wave a b) 0 j) :
    j=pin := by
  apply Classical.byContradiction
  intro q
  apply g
  change visit false a 0 j=visit false b 0 j
  rw [Switch.start,Switch.start,l.only j q]

theorem Literal.away (l : Literal a b pin cap) (p : 2≤pin)
    (t j : Nat) (g : Diff (wave a b) t j) : 2≤j := by
  apply Nat.le_of_not_gt
  intro z
  exact g ((retained false a b t pin).mpr
    (fun k q => l.only k (Nat.ne_of_lt q)) j (by omega))

theorem Wide.distant (w : Wide R i a b) (h : Tower s d R) (bound : Nat) :
    ∃t j,bound≤j ∧ Diff (wave a b) t j := by
  obtain ⟨m,l,t,e⟩ := w bound
  have r : bound≤site R i m := Nat.le_trans (Nat.le_of_lt l) (Nat.le_of_lt (beyond h i m))
  by_cases q : Diff (wave a b) (moment i 0 t) (site R i m)
  · exact ⟨_,_,r,q⟩
  have z : data false a (moment i 0 t) (site R i m)=
      data false b (moment i 0 t) (site R i m) := Classical.byContradiction q
  refine ⟨moment i 0 (t+1),site R i m,r,?_⟩
  intro y
  apply e
  rw [request,request,direct,direct]
  exact (show ∀a b c d : Bool,a=c → b=d → (a ^^ b)=(c ^^ d) by decide) _ _ _ _ z y

theorem arrivals (h : Tower s d R) (e : Edge s d) (i : Nat) (p : Chain.Signs) :
    ∃a b pin cap,Literal a b pin cap ∧ R (i+2)≤pin ∧
      ∀bound,pin<bound → ∃events r t,Arrives (wave a b) pin bound events r t := by
  obtain ⟨a,b,pin,cap,l,q,w⟩ := sensitive h e i p
  have m : 7≤R (i+2) := h.low ▸ h.order (Nat.zero_le _)
  exact ⟨a,b,pin,cap,l,q,fun bound z =>
    WriteChain.crossing (follows a b) l.given (l.away (by omega)) z (w.distant h _)⟩

end Field.Pair.Prime.Epoch.Half.Memory.Switch.Register.Fixed
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
