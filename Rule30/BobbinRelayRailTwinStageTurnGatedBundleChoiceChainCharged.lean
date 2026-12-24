import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainTagReturnResume
import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainTagReturnNeedle
import Rule30.TwoResidueShape

/-!
Put the multiplier and the offset of each residue branch in two
physical slots. Every program of a given format will use the same
probing protocol. The controller receives no residue table.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Charged
open Two.Residue

def factor (G : Nat) := 2*G+1
def line (M : Machine) (i : Nat) := (M.lookup i).getD ⟨M.d,i%M.d⟩

def opcode (M : Machine) (i : Nat) :=
  match M.lookup i with
  | none => 0
  | some e => e.a+1

def action (d j : Nat) := if j=1 then d else j-2

def payment (M : Machine) (i : Nat) :=
  M.d*((line M i).b+1)-(i%M.d+1)

def record (M : Machine) (s : Nat) :=
  if s%2=0 then opcode M (s/2) else payment M (s/2)

def stock (M : Machine) (G : Nat) :=
  Tag.Return.punch G (2*M.d) (record M)

def Fits (M : Machine) (G : Nat) :=
  ∀s<M.d, opcode M s<G ∧ payment M s<G

def Live (x : Row) (M : Machine) (G i : Nat) :=
  Tag.Return.Fresh x (stock M G) (factor G*i)

variable {M : Machine} {G : Nat}

theorem room (h : Fits M G) : ∀s<2*M.d,record M s<G := by
  intro s v
  have u := h (s/2) (by omega)
  unfold record
  split <;> omega

theorem positive (h : Fits M G) : 0<G :=
  Nat.lt_of_le_of_lt (Nat.zero_le _) (h 0 M.pos).1

theorem width (M : Machine) : 0<2*M.d := Nat.mul_pos (by decide) M.pos

theorem paired (M : Machine) (i : Nat) :
    record M ((2*i)%(2*M.d))=opcode M i ∧
    record M ((2*i+1)%(2*M.d))=payment M i := by
  have a := Nat.mod_lt i M.pos
  have t := Nat.mod_add_div i M.d
  have e : 2*i=2*(i%M.d)+(2*M.d)*(i/M.d) := by
    rw [Nat.mul_assoc 2 M.d];omega
  have b : 2*i+1=2*(i%M.d)+1+(2*M.d)*(i/M.d) := by omega
  have v (k : Nat) : 2*k/2=k ∧ (2*k+1)/2=k := by omega
  constructor
  · rw [e,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega),record,if_pos (by omega),
      (v _).1]
    simp only [opcode,Machine.lookup,Nat.mod_mod]
  rw [b,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega),record,if_neg (by omega),
    (v _).2]
  simp only [payment,line,Machine.lookup,Nat.mod_mod]

theorem order (M : Machine) (i : Nat) :
    action M.d (opcode M i+1)=(line M i).a ∧
    (opcode M i+1=1 ↔ M.done i) := by
  unfold line action opcode Machine.done
  cases M.lookup i <;> simp

theorem evaluate (M : Machine) (i : Nat) :
    M.next i=(line M i).a*(i/M.d)+(line M i).b := by
  rw [Machine.next,line]
  cases M.lookup i with
  | none =>
    change i=M.d*(i/M.d)+i%M.d
    rw [Nat.add_comm,Nat.mod_add_div]
  | some => rfl

theorem amount (M : Machine) (i : Nat) :
    i+payment M i+1=M.d*(i/M.d+(line M i).b+1) := by
  have t := Nat.mod_add_div i M.d
  have u := Nat.mod_lt i M.pos
  rw [payment,Nat.mul_succ,Nat.mul_succ,Nat.mul_add]
  omega

theorem seed (M : Machine) (G i : Nat) :
    Live (Flow.row (Flow.input (factor G*i)) (Flow.extent (factor G*i))
      (Flow.bias (factor G*i)) 0 (stock M G)) M G i :=
  ⟨_,_,_,Flow.load _,rfl⟩

end Charged

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
