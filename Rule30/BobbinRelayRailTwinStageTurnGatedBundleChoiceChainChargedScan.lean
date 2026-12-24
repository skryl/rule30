import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainChargedMeet

/-!
Combine actual first-low scans and marker contacts. Changing one physical
payment slot with constant opcode changes a specific Rule 30 cell and the
successor event even when the observer and finite input patch are fixed.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Charged
open Two.Residue

open Tag.Return.Needle
open Flow.Paths (Point tap)

variable {M : Machine} {G d i k j n a r t m : Nat} {x : Row}

/-- Actual probe protocol. The parameters k,t,m,n index arrivals in the
proof. At runtime the first two scans use one phase modulo d and one
bounded opcode. The third scan begins at a contact. -/
def Scan (x : Row) (G d k j t m n : Nat) :=
  let a := action d j
  let r := k%d
  let b := offset G d a r
  opening x G k ∧ command x G k j ∧
    chase G d a b k t=needle G d a b m ∧ result x G d a r m n

theorem steering (h : Fits M G) (f : Live x M G i) :
    Scan x G M.d k j t m n ↔
      k=i ∧ j=opcode M i+1 ∧ t=i ∧ m=i ∧ n=M.next i := by
  dsimp only [Scan]
  rw [found h f]
  by_cases e : k=i
  · subst k
    rw [issued h f]
    by_cases c : j=opcode M i+1
    · subst j
      rw [(order M i).1,hit (positive h) M.pos (bounded h i).2.2]
      by_cases u : m=i
      · subst m
        rw [result,earliest (i:=M.next i) (fun _ l => value h f l)]
        simp only [true_and,and_true,eq_comm (a:=t)]
      simp [u,Ne.symm u]
    simp [c]
  simp [e]

theorem finite (h : Fits M G) (f : Live x M G i)
    (w : Scan x G M.d k j t m n) :
    k%M.d<M.d ∧ 1≤j ∧ j≤G ∧ action M.d j≤G ∧
    j≤offset G M.d (action M.d j) (k%M.d) := by
  obtain ⟨rfl,rfl,_,_,_⟩ := (steering h f).mp w
  have u := bounded h k
  have l := Nat.mod_lt k M.pos
  rw [(order M k).1]
  exact ⟨l, by omega, u.2.1,u.2.2,Nat.le_trans u.2.1 (ample (positive h) u.2.2 l).1⟩

/-- Two physical stocks have identical opcodes, dimension and input.
Only the second slot of residue zero is punched differently. -/
def pair (b : Nat) : Machine :=
  ⟨2,by decide,fun r => if r.val=0 then some ⟨0,b⟩ else none⟩

def loaded (M : Machine) (G i : Nat) :=
  Flow.row (Flow.input (factor G*i)) (Flow.extent (factor G*i))
    (Flow.bias (factor G*i)) 0 (stock M G)

def twin (b : Nat) := loaded (pair b) 4 0

theorem small (v : i<2) : Fits (pair i) 4 := by
  intro s l
  change s<2 at l
  have c : s=0 ∨ s=1 := by omega
  have b : i=0 ∨ i=1 := by omega
  rcases c with rfl|rfl <;> rcases b with rfl|rfl <;> decide

theorem pairedCell (v : i<2) :
    tap (twin i) (187410,275048)=(i != 0) := by
  have y : (pair i).next 0=i := by
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;> decide
  have o : output 4 (pair i).d (line (pair i) 0).a (0%(pair i).d) 0 0=(187410,275048) := by
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;> decide
  have e := value (small v) (seed (pair i) 4 0)
    (n:=0) (Nat.zero_le _)
  rw [y,o] at e
  rw [bne_comm]
  exact e

theorem splitPayment :
    Scan (twin 0) 4 2 0 2 0 0 0 ∧ Scan (twin 1) 4 2 0 2 0 0 1 ∧
    Rule30.run (twin 0) 187410 (-87230)=false ∧
    Rule30.run (twin 1) 187410 (-87230)=true := by
  exact ⟨(steering (small (i:=0) (by decide)) (seed ..)).mpr ⟨rfl,rfl,rfl,rfl,rfl⟩,
    (steering (small (i:=1) (by decide)) (seed ..)).mpr ⟨rfl,rfl,rfl,rfl,rfl⟩,
    pairedCell (i:=0) (by decide),pairedCell (i:=1) (by decide)⟩

theorem distinct : twin 0 ≠ twin 1 := by
  intro e
  have t := splitPayment.2.2.1
  rw [e,splitPayment.2.2.2] at t
  contradiction

end Charged

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
