import Rule30.ComplexityBellTable

/-! From a complete circuit or quantified formula to a fixed
first-report decision and a raw cell one physical tick later. -/
namespace Rule30.Complexity.Packed.Binary.Patch.Race
open ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel.Field.Pair.Prime
open Balanced (Op)
open Rotor
set_option maxHeartbeats 3200000
set_option Elab.async false

variable {α : Type} {b : Bool} {m : Nat} {f : Nat → Bool} {w : List Op}

def Decides (x : Row) (b : Bool) :=
  (Bell.Wins x ↔ b=true) ∧ ∃t, Bell.First x (!b) t ∧ Rule30.run x (t+1) (-10984)=b

theorem result (low : Bool) (a : Prints f (bits w)) (e : (bits w).length=2^m) (h : Holds w b) :
    Decides (install m (emit low m f)) b := by
  have g : Program.bit (bits w)=(!b) := by
    rw [Program.bit,label h]
    cases b <;> decide
  rw [physical low a e,Decides,Bell.win,g]
  refine ⟨by cases b <;> decide,Program.clock (bits w),?_,?_⟩
  · rw [Bell.exactFirst,g,Bool.true_and]
    exact ⟨rfl,rfl⟩
  rw [Bell.response,g,Bool.true_and,Bool.not_not]

theorem circuit (v : Fin m → Bool) (p : High.Net m) (j : Fin m)
    (h : Prints f (bits (Top.tape v p j))) :
    let width := 4*p.length+5
    Decides (install width (emit false width f)) (High.value v p j) :=
  result false h (Top.count _ _ _) (padded (High.correct v p j) (Top.preserve _ _ _))

open Symbolic (Move play)
open Pulse.Five (Formula)

theorem quantified [DecidableEq α] (v : Formula α) (qs : List (Move α)) (k : Nat)
    (l : (Low.sheet v).length≤2^k) (h : Prints f (bits (Bottom.tape v k qs))) :
    let width := 3+(4*qs.length+k)
    Decides (install width (emit true width f)) (play v.eval qs (fun _=>false)) := by
  have g : Holds (Low.strip v qs) (play v.eval qs (fun _=>false)) :=
    (Low.sheetGood v).full qs ⟨_,Low.sheetSize v⟩ (fun _=>false)
  exact result true h (Bottom.count _ _ l) (padded g (Bottom.preserve _ _ _ _))

end Rule30.Complexity.Packed.Binary.Patch.Race
