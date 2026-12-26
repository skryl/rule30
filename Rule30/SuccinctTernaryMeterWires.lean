import Rule30.SuccinctTernaryMeterSeed

/-!
The meter adds only constants. Its launch uses exactly the same
eleven positive input pins shifted by the fixed leading test.
-/
namespace Rule30.Succinct.Ternary
open RingScan
open ForwardLoom.Bobbin.Relay
open Rail.Profile.TwentyThree.ArrayBit.Parallel
open Field Field.Pair Field.Pair.Prime
open Rail.Profile.Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open SelectMap
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000

namespace Meter
open Switch (load_append load_late load_early)
open Complexity.Positive (Pin)

def wire (i : Nat) : Pin Index :=
  if i<8912 then Complexity.Uniform.literal (Switch.load test Switch.zero i)
  else if i<182194 then SelectMap.position record (i-8912)
  else Complexity.Uniform.literal (Switch.load bump Switch.zero (i-182194))

theorem projection (r : Value) (i : Nat) :
    Switch.load (group r) Switch.zero i=Complexity.Positive.load r (wire i) := by
  rw [group,load_append,load_append,wire]
  by_cases a : i<8912
  · rw [if_pos a,Complexity.Uniform.value]
    exact load_early _ _ _ _ (by rw [leadSize];omega)
  rw [if_neg a,load_late _ _ _ (by rw [leadSize];omega),leadSize]
  by_cases b : i<182194
  · rw [if_pos b,SelectMap.projected]
    exact load_early _ _ _ _ (by rw [SelectMap.span_eq,sizes.2.2.1];omega)
  rw [if_neg b,load_late _ _ _ (by rw [SelectMap.span_eq,sizes.2.2.1];omega),
    SelectMap.span_eq,sizes.2.2.1,Complexity.Uniform.value,show i-8912-173282=i-182194 by omega]

theorem offset (i : Nat) (k : Index) :
    wire i=.x k ↔ 8912≤i ∧ i<182194 ∧ (i-8912,k)∈sites := by
  have c : ∀v : Bool, Complexity.Uniform.literal v≠(Pin.x k) := by
    intro v
    cases v <;> simp [Complexity.Uniform.literal]
  rw [wire]
  split
  next a =>
    simp [c,Nat.not_le.mpr a]
  next a =>
    split
    next b => simp [exactPins,b,Nat.le_of_not_gt a]
    next b => simp [c,b]

theorem pins (s : Stream) (j i : Nat) (h : i<195134) :
    start s (-36-↑(195134*j+i:Nat))=Complexity.Positive.load (s j) (wire i) := by
  rw [direct,address _ _ _ h,projection]

theorem constant (s v : Stream) (j i : Nat) (h : i<195134)
    (f : ∀k,¬(8912≤i ∧ i<182194 ∧ (i-8912,k)∈sites)) :
    start s (-36-↑(195134*j+i:Nat))=start v (-36-↑(195134*j+i:Nat)) := by
  rw [pins _ _ _ h,pins _ _ _ h]
  cases e : wire i with
  | z | o => rfl
  | x k => exact False.elim (f k ((offset _ _).mp e))

theorem inputBit (s : Stream) (j i : Nat) (k : Index) (h : i<173282) (e : (i,k)∈sites) :
    start s (-36-↑(195134*j+(8912+i):Nat))=s j k := by
  rw [pins _ _ _ (by omega),
    (offset _ k).mpr ⟨by omega,by omega,by rw [Nat.add_sub_cancel_left];exact e⟩]
  rfl

end Meter
end Rule30.Succinct.Ternary
