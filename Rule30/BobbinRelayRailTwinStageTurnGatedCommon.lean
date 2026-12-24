import Rule30.BobbinRelayRailTwinStageTurnGatedFamily
import Rule30.BobbinRelayRailTwinStageTurnGatedLiteral

/-!
Every family member has the same 1958-ray western period, in the
same absolute phase. Exactly two adjacent sites choose between
indefinite growth and eventual underflow.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Family
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 8000000

/-- Absolute ray numbers, independent of both k and the selected branch. -/
def exterior (i : Nat) := word ⟨true,true⟩ ((i-22)%1958)

theorem common (k : Nat) (stop : Bool) (i : Nat) (h : 22+1958*(k+1)≤i) :
    input false (program k stop) i=exterior i := by
  let j := (i-22)/1958
  let r := (i-22)%1958
  have l : r<1958 := Nat.mod_lt _ (by decide)
  have a : 22+1958*j+r=i := by unfold j r;omega
  have v := literal false (program k stop) j r l
  rw [a,later _ _ j (by unfold j;omega)] at v
  exact v

theorem difference (k i : Nat) :
    input false (program k true) i ≠ input false (program k false) i ↔
    i=1157+1958*k ∨ i=1158+1958*k := by
  by_cases h : i<22
  · rw [input,input,Rec.concat,Rec.concat,if_pos h,if_pos h]
    simp;omega
  let j := (i-22)/1958
  let r := (i-22)%1958
  have l : r<1958 := Nat.mod_lt _ (by decide)
  have a : 22+1958*j+r=i := by unfold j r;omega
  rw [←a]
  by_cases e : j=k
  · rw [e,wires _ _ _ _ l,wires _ _ _ _ l]
    simp only [program,Nat.lt_irrefl,if_false,if_true,Bool.not_true,Bool.not_false]
    by_cases v : r=1135 ∨ r=1136
    · simp only [if_neg (show ¬(r=156 ∨ r=157) by omega),if_pos v]
      simp;omega
    rw [if_neg v,if_neg v]
    simp;omega
  have u : program k true j=program k false j := by
    simp [program,e]
  rw [literal _ _ _ _ l,literal _ _ _ _ l,u]
  simp;omega

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Family
