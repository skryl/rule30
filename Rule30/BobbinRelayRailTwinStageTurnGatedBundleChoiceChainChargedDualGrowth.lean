import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainChargedDualLoop

/-!
Two tables with one common opcode and opposite choices of the signed
payment. For every input the credit scans coincide and the signs disagree.
The first table grows strictly once started at any integer at least four.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Charged
open Two.Residue

namespace Dual

open Flow.Paths (Point tap)

variable {i j : Nat}

/-- Both rows have the same slope 3 and the same control logic.
The two payment slots select opposite values. -/
def fork (flip : Bool) : Machine :=
  ⟨2,by decide,fun r => some ⟨3,if flip then 1-r.val else r.val⟩⟩

def grain := fork true
def digit (b : Bool) (i : Nat) := if b then 1-i%2 else i%2

theorem space (b : Bool) : Room (fork b) 5 := by
  refine ⟨?_,show 2*2≤5 by decide⟩
  intro r l
  change r<2 at l
  rcases (show r=0 ∨ r=1 by omega) with rfl|rfl <;> cases b <;> decide

theorem fields (b : Bool) (i : Nat) :
    (line (fork b) i).a=3 ∧ (line (fork b) i).b=digit b i ∧ opcode (fork b) i+1=5 := by
  exact ⟨rfl,rfl,rfl⟩

theorem successor (b : Bool) (i : Nat) :
    (fork b).next i=3*(i/2)+digit b i := rfl

theorem receipt (b : Bool) (i : Nat) :
    count (fork b) i=3*(i/2)+1 ∧ sign (fork b) i=(digit b i != 0) := by
  rw [count,successor,sign,(fields b i).2.1,mark]
  have h : digit b i≤1 := by unfold digit;split <;> omega
  split <;> simp_all <;> omega

theorem shared (b : Bool) (i : Nat) :
    let x := loaded (fork b) 5 i
    let n := 3*(i/2)+1
    opening x 5 i ∧ command x 5 i 5 ∧
      First (fun t => tap x (probe 5 2 3 (i%2) i t)) n ∧
      tap x (flag 5 2 3 (i%2) i n)=(digit b i != 0) := by
  have h := space b
  have f := seed (fork b) 5 i
  have a := raw h f
  rw [(fields b i).1,(receipt b i).1,(receipt b i).2] at a
  exact ⟨(found h.1 f).mpr rfl,(issued h.1 f).mpr (fields b i).2.2.symm,
    (earliest a.1).mpr rfl,a.2⟩

theorem differ (i : Nat) :
    let n := 3*(i/2)+1
    let p := flag 5 2 3 (i%2) i n
    tap (loaded (fork true) 5 i) p≠tap (loaded (fork false) 5 i) p ∧
    (fork true).next i≠(fork false).next i := by
  dsimp only
  rw [(shared true i).2.2.2,(shared false i).2.2.2,successor,successor]
  rcases (show i%2=0 ∨ i%2=1 by omega) with e|e <;> simp [digit,e]

def stepAt (i : Nat) := 3*(i/2)+(1-i%2)
def valueAt (i n : Nat) := iterateSource grain.next i n
def bitAt (i n : Nat) := sign grain (valueAt i n)

theorem stepFormula (i : Nat) : grain.next i=stepAt i := rfl

theorem parity (i : Nat) : sign grain i=(i%2==0) := by
  rw [grain,(receipt true i).2]
  rcases (show i%2=0 ∨ i%2=1 by omega) with e|e <;> simp [digit,e]

theorem rise (l : 4≤i) : i<grain.next i := by
  rw [stepFormula,stepAt];omega

theorem spacing (l : i<j) (e : sign grain i=sign grain j) :
    grain.next i<grain.next j ∧ 2*(grain.next j-grain.next i)=3*(j-i) := by
  rw [parity,parity] at e
  have v : i%2=j%2 := by
    have t : i%2=0 ↔ j%2=0 := by rw [←beq_iff_eq,e,beq_iff_eq]
    omega
  rw [stepFormula,stepFormula,stepAt,stepAt]
  omega

end Dual

end Charged

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
