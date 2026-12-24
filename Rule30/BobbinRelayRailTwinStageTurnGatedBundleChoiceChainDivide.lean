import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainShared

/-!
The same HOLD bridge with one more selector per extra unit of divisor.
A rear zero reloads a finite preset and increments the front.
This gives unary division by every positive integer, in a single patch
with a specified number of bridges.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Divide

variable {x s : Tape} {n B i j r k d : Nat} {f : Tape → Tape}

/-- The divisor is d+1. The input and both registers are unrestricted. -/
def phase (d : Nat) := 181+11*d
def gain (d : Nat) := 1171+87*d
def reload (d j : Nat) := if j=0 then d else j-1

theorem transition (p : Reread.Ready x n (B+i) j false (seed (d+1))) (s : Tape) :
    Reread.Ready
      (Double.prepare (steps x 28) (n+span (d+1)) (phase d) s)
      (n+span (d+1)) (B+gain d+credit i j) (reload d j) false s := by
  have z : behind (d+1)+update j (d+1)+111=phase d+reload d j := by
    cases j <;> simp [behind,update,phase,reload] <;> omega
  have e := adapter p (r:=phase d) (by omega) s
  rw [z,Nat.add_sub_cancel_left] at e
  rw [show B+gain d+credit i j=B+914+76*(d+1)+credit i j+phase d by
    unfold gain phase;omega]
  exact e

def build (f : Tape → Tape) (n d : Nat) : Nat → Tape → Tape
  | 0,s => f s
  | k+1,s =>
    Double.prepare (steps (build f n d k (seed (d+1))) 28)
      (n+span (d+1)*(k+1)) (phase d) s

def rear (d j : Nat) : Nat → Nat
  | 0 => j
  | k+1 => reload d (rear d j k)

def zeros (d j : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => zeros d j k+(rear d j k==0).toNat

def count (B d k : Nat) := B+gain d*k
def edge (n d k : Nat) := n+span (d+1)*k

theorem cycle (p : Supports f n B i j) (d k : Nat) (s : Tape) :
    Reread.Ready (build f n d k s) (edge n d k) (count B d k+(i+zeros d j k))
      (rear d j k) false s := by
  induction k generalizing s with
  | zero =>
    simp only [build,edge,count,zeros,rear,Nat.mul_zero,Nat.add_zero]
    exact p s
  | succ k ih =>
    have e := transition (ih (seed (d+1))) s
    rw [build,show n+span (d+1)*(k+1)=edge n d k+span (d+1) by
        rw [Nat.mul_succ,←Nat.add_assoc];rfl,
      show edge n d (k+1)=edge n d k+span (d+1) by unfold edge;rw [Nat.mul_succ,←Nat.add_assoc],
      show count B d (k+1)=count B d k+gain d by unfold count;rw [Nat.mul_succ,←Nat.add_assoc],
      rear,zeros,←Nat.add_assoc i]
    exact e

theorem balance (d j k : Nat) :
    rear d j k+k=j+(d+1)*zeros d j k ∧ rear d j k≤max d (j-k) := by
  induction k with
  | zero => simp [rear,zeros] <;> omega
  | succ k ih =>
    rw [rear,zeros]
    cases e : rear d j k with
    | zero =>
      simp only [beq_self_eq_true,Bool.toNat_true,Nat.mul_succ]
      rw [show reload d 0=d by simp [reload]]
      omega
    | succ t =>
      rw [show reload d (t+1)=t by simp [reload],
          show ((t+1==0).toNat)=0 by simp,Nat.add_zero (zeros d j k)]
      omega

/-- The register stores a complement in a known unary input interval. -/
def encode (d k a : Nat) := k-a+d

theorem divide {a : Nat} (v : a≤k) (d : Nat) :
    zeros d (encode d k a) k=a/(d+1) ∧
    rear d (encode d k a) k=d-a%(d+1) := by
  let j := encode d k a
  let c := zeros d j k
  let b := rear d j k
  have h : b+k=j+(d+1)*c ∧ b≤max d (j-k) := balance d j k
  have e : j=k-a+d := rfl
  have u : b≤d := by omega
  have p : a=d-b+(d+1)*c := by omega
  have l : d-b<d+1 := by omega
  have w : a/(d+1)=c := by
    rw [p,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt l,Nat.zero_add]
  have z : a%(d+1)=d-b := by rw [p,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt l]
  exact ⟨w.symm,show b=d-a%(d+1) by omega⟩

theorem result {a : Nat} (p : Supports f n B i (encode d k a)) (v : a≤k) (s : Tape) :
    Reread.Ready (build f n d k s) (edge n d k)
      (count B d k+(i+a/(d+1))) (d-a%(d+1)) false s := by
  obtain ⟨u,w⟩ := divide v d
  rw [←u,←w]
  exact cycle p d k s

end Divide

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
