import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainBalancedAdjust

/-!
Four slots per residue. The middle adjustments compensate the selected
residue internally so the external marker does not need to know it.
The program repeats exactly on the western half-line.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Balanced
open Two.Residue (Machine)

def scale (G : Nat) := 5*G-1
def base (G k : Nat) := (G+G)*(4*k)
def arm (G k j : Nat) := base G k+(G+G)*j

def weight (M : Machine) (k : Nat) := (Charged.line M k).a*(k%M.d)+1
def fee (d b : Nat) := if b=0 then 0 else d*(b-1)+1
def payment (M : Machine) (k : Nat) := fee M.d (Charged.line M k).b

def issue (M : Machine) (G k j : Nat) :=
  if j=0 then direct G (Charged.opcode M k)
  else if j=1 then adjust G (weight M k)
  else if j=2 then direct G (payment M k)
  else adjust G (G+1-weight M k)

def bank (M : Machine) (G : Nat) : Flow.Program := fun s =>
  issue M G (s/(G+G)/4) (s/(G+G)%4) (s%(G+G))

def Room (M : Machine) (G : Nat) :=
  M.d≤G ∧ ∀k, Charged.opcode M k<G ∧ weight M k≤G ∧ payment M k<G

def Active (x : Row) (M : Machine) (G i : Nat) := Tag.Return.Fresh x (bank M G) i

variable {G d k : Nat} {M : Machine}

theorem positive (h : Room M G) : 0<G := Nat.lt_of_lt_of_le M.pos h.1

theorem stride (h : Room M G) (k : Nat) : (Charged.line M k).a≤G := by
  have t := (h.2 k).1
  unfold Charged.line
  cases e : M.lookup k with
  | none => exact h.1
  | some v =>
    rw [Charged.opcode,e] at t
    change v.a+1<G at t
    change v.a≤G
    omega

theorem phase (M : Machine) (k l : Nat) :
    Charged.line M (k+M.d*l)=Charged.line M k ∧
    Charged.opcode M (k+M.d*l)=Charged.opcode M k := by
  simp only [Charged.opcode,Charged.line,Machine.lookup,Nat.add_mul_mod_self_left,and_self]

theorem price (M : Machine) (k : Nat) :
    payment M ((M.d+1)*k)=payment M k ∧ weight M ((M.d+1)*k)=weight M k := by
  simp only [weight,payment,Nat.add_mul,Nat.one_mul,Nat.add_comm (M.d*k),Nat.add_mul_mod_self_left,
    (phase M k k).1,and_self]

theorem repeats (h : Room M G) (n : Nat) :
    Flow.after (bank M G) (base G (M.d*n))=bank M G := by
  have z := positive h
  funext k
  dsimp only [Flow.after,bank,base]
  rw [Nat.add_mul_div_left _ _ (by omega),Nat.add_mul_mod_self_left,
    Nat.add_mul_div_left _ _ (by omega),Nat.add_mul_mod_self_left]
  simp only [issue,weight,payment,(phase M _ n).1,(phase M _ n).2,Nat.add_mul_mod_self_left]

theorem one (h : Room M G) (k : Nat) {j : Nat} (l : j<4) :
    Slot (bank M G) (arm G k j) G (issue M G k j) := by
  have z := positive h
  intro a y
  have t : arm G k j+a=a+(G+G)*(j+4*k) := by rw [arm,base,Nat.mul_add];omega
  rw [bank,t,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt y,
    Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt y,Nat.zero_add,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt l,
    Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt l,Nat.zero_add]

theorem further (G k j : Nat) : arm G k (j+1)=arm G k j+(G+G) := by
  rw [arm,arm,Nat.mul_succ,Nat.add_assoc]

theorem full (G k : Nat) : arm G k 4=base G (k+1) := by
  rw [arm,base,base,Nat.mul_succ 4 k,Nat.mul_add (G+G)]

end Balanced

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
