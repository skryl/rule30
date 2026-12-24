import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixPartition

/-!
Finite differences on Boolean tables for a physical chain.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

/-- An arbitrary table with two seed choices and a stream of auxiliary bits. -/
abbrev Table := Bool → Bool → Tape → Bool

def setBit (z : Tape) (j : Nat) (b : Bool) : Tape :=
  fun i => if i=j then b else z i

def diff (f : Table) (j : Nat) : Table :=
  fun u v z => f u v (setBit z j false) ^^ f u v (setBit z j true)

/-- XOR of all outputs as the two seed bits and first j auxiliary bits vary.
The rest of the stream defaults to zero. -/
def top : Nat → Table → Bool
  | 0,f =>
    let z : Tape := fun _ => false
    (f false false z ^^ f true false z) ^^ (f false true z ^^ f true true z)
  | j+1,f => top j (diff f j)

theorem top_xor (f g : Table) (j : Nat) :
    top j (fun u v z => f u v z ^^ g u v z)=(top j f ^^ top j g) := by
  induction j generalizing f g with
  | zero =>
    simp only [top]
    rw [Write.cross _ (g false false _) _ _,Write.cross _ (g false true _) _ _,Write.cross]
  | succ j ih =>
    rw [top,top,top,←ih]
    congr 1
    funext u v z
    exact Write.cross _ _ _ _

theorem top_not (f : Table) (j : Nat) :
    top j (fun u v z => !(f u v z))=top j f := by
  have h (a b : Bool) : ((!a) ^^ (!b))=(a ^^ b) := by cases a <;> cases b <;> rfl
  cases j with
  | zero => simp only [top,h]
  | succ j =>
    rw [top,top]
    congr 1
    funext u v z
    exact h _ _

theorem top_free {f : Table} (h : ∀v z,f false v z=f true v z) (j : Nat) :
    top j f=false := by
  induction j generalizing f with
  | zero => simp only [top,h,Bool.xor_self]
  | succ j ih =>
    rw [top]
    apply ih
    intro v z
    simp only [diff,h]

theorem top_both {f : Table} {j : Nat} (h : top j f=true) (b : Bool) :
    ∃u v z, f u v z=b := by
  classical
  by_cases e : ∃u v z, f u v z=b
  · exact e
  have g (u v : Bool) (z : Tape) : f u v z≠b := fun p => e ⟨u,v,z,p⟩
  have a : ∀v z,f false v z=f true v z := by
    intro v z
    have q := g false v z
    have r := g true v z
    cases b <;> cases s : f false v z <;> cases t : f true v z <;>
      first | rfl | exact False.elim (q s) | exact False.elim (r t)
  rw [top_free a] at h
  contradiction

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain
