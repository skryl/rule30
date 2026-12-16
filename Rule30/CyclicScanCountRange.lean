import Rule30.CyclicScanCountDate

/-! Every post-input lifetime in the even range [0, 2m] is realized on the same board size. The very same installation stays silent for a live input. -/
namespace Rule30.CyclicScan.Count
open HiddenTile HiddenTile.Pace HiddenTile.Pace.Piece
open Ruler (frame)
set_option Elab.async false

open CyclicBank (move beginTape Stops)

def exampleTape : Nat → Nat → List Bool
  | 0,_ => []
  | m+1,b => false::decide (0<b)::exampleTape m (b-1)

theorem realizes (m b : Nat) (l : b≤m) :
    let v := exampleTape m b
    v.length=2*m ∧ (encode v).length=m ∧ high (encode v)=0 ∧ low (encode v)=b := by
  induction m generalizing b with
  | zero =>
    have := Nat.eq_zero_of_le_zero l
    subst b;exact ⟨rfl,rfl,rfl,rfl⟩
  | succ m ih =>
    obtain ⟨a,h,c,d⟩ := ih (b-1) (by omega)
    dsimp only
    rw [exampleTape,show encode (false::decide (0<b)::exampleTape m (b-1))=
      (false,decide (0<b))::encode (exampleTape m (b-1)) by rfl]
    simp only [List.length_cons,h,a,high,low,List.map_cons,List.count_cons] at *
    by_cases e : 0<b <;> simp [e] <;> omega

theorem dates (k m b : Nat) (l : b≤m) :
    ∃v : List Bool, v.length=2*m ∧ (encode v).length=m ∧
      Balance.firstAt ((code k).row v) (date k m b) ∧ haltedAt v (2*m+2*b) := by
  obtain ⟨a,h,c,d⟩ := realizes m b l
  refine ⟨exampleTape m b,a,h,?_⟩
  rw [first,exactSteps,stops,c,h,d,a]
  simp

theorem forever (k m : Nat) :
    ∃v : List Bool, v.length=2*(m+1) ∧ (encode v).length=m+1 ∧
      ¬Balance.detector.eventually ((code k).row v) := by
  obtain ⟨a,h,c,_⟩ := realizes m 0 (Nat.zero_le _)
  refine ⟨true::false::exampleTape m 0,?_⟩
  rw [correct,stops,show encode (true::false::exampleTape m 0)=
    (true,false)::encode (exampleTape m 0) by rfl]
  simp [a,h,high,List.count_cons,Nat.mul_add]

end Rule30.CyclicScan.Count
