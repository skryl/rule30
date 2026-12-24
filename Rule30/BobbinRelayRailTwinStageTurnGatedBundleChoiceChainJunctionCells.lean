import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainJunctionPort

/-!
Two physical field decoders. The second uses an offset from the intervening slot.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Junction
open Two.Residue (Machine)
open Balanced (Room bank scale beat linePort bounded channels weight payment)
open Flow.Paths (Point tap localStep)

variable {M : Machine} {x : Row} {G A i w : Nat} {l : Option Nat}

def command (x : Row) (G A k : Nat) (l : Option Nat) :=
  tap x (Flow.Paths.join (mark G A k) (Balanced.wire G l))=false

def slot (G z w : Nat) := outlet G 2 (3*G-z) (encode w)

def fee (x : Row) (G A k z w : Nat) :=
  tap x (Flow.Paths.join (mark G A k) (slot G z w))=false

theorem instruction (h : Room M G) (p : Runs x M G A i) (r : bounded G l) :
    command x G A i l ↔ l=linePort M i := by
  have d : Direct M G i 0 0 (Charged.opcode M i) :=
    ⟨by simpa [Balanced.arm,Balanced.Fresh] using Balanced.complete h i,Balanced.opSlot h i,(h.2 i).1⟩
  have u : outlet G 0 0 l=Balanced.wire G l := by
    simp [outlet,Tag.Return.Needle.stamp,Flow.Paths.join]
  rw [command,←u,output p d r]
  have b : encode (Charged.opcode M i)=linePort M i := by
    unfold Charged.opcode linePort
    cases M.lookup i <;> rfl
  rw [b]

theorem paid (h : Room M G) (p : Runs x M G A i) (r : w<G) :
    fee x G A i (Balanced.weight M i) w ↔ w=payment M i := by
  have d : Direct M G i 2 (3*G-Balanced.weight M i) (payment M i) := by
    refine ⟨?_,Balanced.paySlot h i,(h.2 i).2.2⟩
    have a : scale G*i+(3*G-Balanced.weight M i)=Balanced.leading M G i := by
      have := (h.2 i).2.1
      rw [Balanced.leading]
      omega
    rw [a,show G*(4*i)+G*2=G*(4*i)+G+G by omega]
    exact Balanced.paid h (Balanced.complete h i)
  rw [fee,slot,output p d (fits r),injective]

end Junction

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
