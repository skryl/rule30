import Rule30.BobbinRelayRailTwentyThreeStrikeSpeed

/-! Propagation from the two incoming controls through the rotating nominal word. This argument only assumes that every site through the addressed operand is intact at the start of the interval. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Strike
open RingScan Carry Shadow.Control Counter Fifteen Fifteen.Branch.Pick
open Fifteen.Branch.Pick.Short.Growth Fifteen.Branch.Pick.Short
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

def beginPhase (b : Bool) (t : Nat) : Fin 46 := ⟨(t+23*b.toNat)%46,by omega⟩

theorem labeling (b : Bool) (t n : Nat) :
    Watch.state b (t+n)=Watch.state false (((beginPhase b t).val+n)%46) := by
  apply Prod.ext
  · dsimp only [Watch.state,beginPhase,phase]
    cases b
    · rw [Bool.toNat_false,show ((t+23*0)%46+n)%46/23%2=(t+n)/23%2 by omega]
    rw [Bool.toNat_true,show ((t+23*1)%46+n)%46/23%2=1-(t+n)/23%2 by omega]
    rcases show (t+n)/23%2=0 ∨ (t+n)/23%2=1 by omega with e|e <;> rw [e] <;> rfl
  apply Fin.ext
  dsimp only [Watch.state,beginPhase]
  omega

def protectedTo (x : Row) (a : Data) (i t d : Nat) :=
  ∀j : Int,j≤ -↑d → sample x i t j=sample (idle a) i t j

variable {x : Row} {a : Data} {i t n d : Nat}

theorem shrink (h : protectedTo x a i t d) :
    protectedTo x a i (t+1) (d+(2-(sample (idle a) i t (-↑d)).toNat)) := by
  intro j l
  have p : (sample (idle a) i t (-↑d)).toNat≤1 := by
    cases (sample (idle a) i t (-↑d)) <;> decide
  rw [tick,tick (idle a),h _ (by omega),h _ (by omega)]
  by_cases f : j+2≤ -↑d
  · rw [h _ f]
  have b : sample (idle a) i t (-↑d)=true := by
    cases e : sample (idle a) i t (-↑d)
    · rw [e,Bool.toNat_false] at l;omega
    rfl
  rw [show j+1= -↑d by omega,b,Bool.true_or,Bool.true_or]

theorem corridor (h : tailEq (sample x i t) (sample (idle a) i t)) (u : n≤246) :
    protectedTo x a i (t+n) (erosion (beginPhase (a i) t).val n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    have b := shrink (ih (by omega))
    have l := speedAt (beginPhase (a i) t) n (by omega)
    rw [nominal _ _ _ _ (by omega) (by omega),labeling (a i) t n] at b
    rw [←Nat.add_assoc,erosion]
    exact b

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Strike
