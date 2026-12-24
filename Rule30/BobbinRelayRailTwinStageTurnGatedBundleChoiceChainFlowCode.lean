import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainFlowRoute
import Rule30.TwoCM

/-! Reserve residue zero for the last instruction label. Ordinary labels shift by one. A halted word retains both counters as the quotient. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Flow
open RingScan Carry Shadow.Control Counter Growth Orbit Divide
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

namespace Relay
open Paths Two.Residue


def mark (m w : Nat) := if w%(m+1)=m then 6*(w-m) else w+1

def code {m : Nat} (c : Two.Ray.State m) := mark m (Two.Residue.encode c)

variable {m : Nat} {c : Two.Ray.State m}

theorem programBits (c : Two.Ray.State m) :
    Two.Residue.encode c%(m+1)=c.pc.val :=
  congrArg Fin.val (fields c.pc (Two.Prime.pack c.x c.y)).1

theorem ordinaryCode (g : c.pc.val≠m) : code c=Two.Residue.encode c+1 := by
  rw [code,mark,programBits,if_neg g]

theorem finalCode (g : c.pc.val=m) :
    code c=Two.Residue.radix m*Two.Prime.pack c.x c.y := by
  rw [code,mark,programBits,if_pos g,Two.Residue.encode,Two.Residue.write,g,Nat.add_sub_cancel_left,Two.Residue.radix]
  ac_rfl

theorem digits (g : c.pc.val≠m) :
    code c%Two.Residue.radix m=Two.Residue.encode c%Two.Residue.radix m+1 ∧ code c/Two.Residue.radix m=Two.Residue.encode c/Two.Residue.radix m := by
  let j : Two.Ray.Label m := ⟨c.pc.val+1,by have := c.pc.isLt;omega⟩
  let k := Two.Prime.pack c.x c.y
  have f : code c=Two.Residue.write j k := by
    dsimp only [j,k]
    rw [ordinaryCode g,Two.Residue.encode,Two.Residue.write,Two.Residue.write]
    dsimp only;omega
  rw [f,Two.Residue.encode,(Two.Residue.split j k).1,(Two.Residue.split j k).2,
    (Two.Residue.split c.pc _).1,(Two.Residue.split c.pc _).2]
  dsimp only [Two.Residue.write,j,k]
  exact ⟨by omega,rfl⟩

theorem marked (c : Two.Ray.State m) : code c%Two.Residue.radix m=0 ↔ c.pc.val=m := by
  by_cases g : c.pc.val=m
  · rw [finalCode g,Nat.mul_mod_right]
    exact iff_of_true rfl g
  rw [(digits g).1]
  omega

def adjust (m : Nat) (e : Line) : Line :=
  if e.b%(m+1)=m then ⟨6*e.a,6*(e.b-m)⟩ else ⟨e.a,e.b+1⟩

theorem adjusted {e : Line} (h : Shape m e) (k : Nat) :
    (adjust m e).eval k=mark m (e.eval k) := by
  obtain ⟨_,a,_,g⟩ := h
  have b : (e.a*k+e.b)%(m+1)=e.b%(m+1) := by
    rw [g,Nat.mul_assoc,Nat.add_comm,Nat.add_mul_mod_self_left]
  simp only [adjust,mark,Line.eval,b]
  split
  · rename_i z
    have l := Nat.mod_le e.b (m+1)
    rw [Nat.add_sub_assoc (show m≤e.b by omega),Nat.mul_add]
    dsimp only
    rw [Nat.mul_assoc]
  dsimp only
  omega

end Relay

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Flow
