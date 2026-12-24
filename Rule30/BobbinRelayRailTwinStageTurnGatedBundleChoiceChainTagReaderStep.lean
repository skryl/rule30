import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainTagReaderRun

/-!
Two consecutive front samples give a quotient pulse. One actual cell
combines the discarded bit with the sign written by the other register.
The terminal event is the first possible high on this command channel.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Tag

namespace Reader

variable {f : Tape → Tape} {n B r q j : Nat} {b : Bool}

def waiting (x : Row) (B r : Nat) := bit x B (2*r) && bit x B (2*r+1)
def fire (x : Row) (B r : Nat) := packet x B r 2
def stop2 (x : Row) (B : Nat) := !bit x B 1 || (!waiting x B 1 && !fire x B 1)

theorem quotient (p : Supports f n B (2*q+(!b).toNat) j) (l : r≤q) :
    waiting (row f n B) B r=(r != q) := by
  rw [waiting,front p (by omega)]
  by_cases e : r=q
  · subst r
    cases b
    · rw [front p (by simp)]
      simp
    simp
  rw [front p (by omega)]
  rw [show (r != q)=true from bne_iff_ne.mpr e]
  simp only [Bool.and_eq_true,bne_iff_ne]
  constructor <;> omega

theorem control (p : Supports f n B (2*q+(!b).toNat) j) (l : r≤q) :
    fire (row f n B) B r=((r==q) && b && (j != 0)) := by
  rw [fire,read p (by omega) 2 (by decide)]
  have e : (2*r==2*q+(!b).toNat)=((r==q) && b) := by
    apply Bool.eq_iff_iff.mpr
    cases b <;> simp <;> omega
  rw [e]
  cases (r==q) && b <;> cases j != 0 <;> decide

/-- The first low pair is where the command may occur. The theorem
leaves all later pulses unconstrained. -/
theorem paired (p : Supports f n B (2*q+(!b).toNat) j) :
    let y := row f n B
    (∀r<q,waiting y B r=true ∧ fire y B r=false) ∧
    waiting y B q=false ∧ fire y B q=(b && (j != 0)) := by
  refine ⟨fun r l => ?_,?_,?_⟩
  · rw [quotient p (by omega),control p (by omega)]
    simp [show r≠q by omega]
  · rw [quotient p (by omega)];simp
  rw [control p (by omega)]
  simp

end Reader

end Tag

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
