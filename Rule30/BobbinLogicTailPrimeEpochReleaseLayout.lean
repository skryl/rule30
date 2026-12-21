import Rule30.BobbinLogicTailPrimeEpochReleaseBoard

/-!
All cells before the boundary are constants or individual assignment
pins, independent of the suffix. The suffix itself has five constants,
three independent bits and an unrestricted continuation.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
namespace Field.Pair.Prime.Epoch.Half.Memory.Indexed
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open SixPulse Command Release
open Rule30.Pulse.Five (Formula)

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 10000000

open Rule30.Complexity
open Positive (Pin)

variable {α : Type}

def plug (d : Fin 4) (y : Bool) (s : Tape) := Rec.concat (raw d y).testBit 8 s

theorem loaded (d : Fin 4) (y : Bool) (s : Tape) :
    Same 8 (plug d y s) (raw d y).testBit := fun _ l => if_pos l

theorem pin (u : Tally.Program α) (r : Formula α) (j : Nat) (l : j<boundary u r) :
    ∃q : Pin α, ∀a s, board a u r s (-↑j)=Positive.load a q := by
  have g (a : α → Bool) (s : Tape) : board a u r s (-↑j)=initial a u r s j := by
    rw [board,RingScan.row,if_neg (by omega),Int.neg_neg,show (j:Int).toNat=j by omega]
  let v := Initial.program u r
  by_cases e : j<wall v
  · obtain ⟨q,h⟩ := Setup.wire v (pad v) j e
    exact ⟨q,fun a s => (g a s).trans (h a (feeder s))⟩
  obtain ⟨k,q⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt e)
  have lk : k<559 := by change j<wall v+559 at l;omega
  let z := fillTrace Switch.two Release.panel.testBit k
  have h (a : α → Bool) (s : Tape) : board a u r s (-↑j)=z := by
    have f : Same 559 (feeder s) Release.panel.testBit := fun _ b => if_pos b
    rw [g,q]
    exact (congrFun (Setup.tail a v (pad v) (feeder s)) k).trans (fillLocalMany f _ _ lk)
  cases p : z
  · exact ⟨.z,fun a s => (h a s).trans p⟩
  exact ⟨.o,fun a s => (h a s).trans p⟩

private theorem raw_bits : ∀ (d : Fin 4) (y : Bool),
    (∀j : Fin 5, (raw d y).testBit j.val=(19:Nat).testBit j.val) ∧
    (raw d y).testBit 5=d.val.testBit 0 ∧
    (raw d y).testBit 6=d.val.testBit 1 ∧ (raw d y).testBit 7=y := by
  decide +kernel

theorem layout (u : Tally.Program α) (r : Formula α) :
    let n := boundary u r
    (∀j<n, ∃q : Pin α, ∀a s, board a u r s (-↑j)=Positive.load a q) ∧
    ∀a d y s,
      let x := board a u r (plug d y s)
      (∀z : Int,0<z → x z=false) ∧
      (∀j<5, x (-↑(n+j:Nat))=(19:Nat).testBit j) ∧
      x (-↑(n+5:Nat))=d.val.testBit 0 ∧
      x (-↑(n+6:Nat))=d.val.testBit 1 ∧
      x (-↑(n+7:Nat))=y ∧
      (∀j, x (-↑(n+8+j:Nat))=s j) := by
  refine ⟨pin u r,fun a d y s => ?_⟩
  obtain ⟨h,g,f,p⟩ := raw_bits d y
  have e (j : Nat) (l : j<8) :=
    (west a u r (plug d y s) j).trans (loaded d y s j l)
  refine ⟨east _ _ _ _,fun j l => (e j (by omega)).trans (h ⟨j,l⟩),
    (e 5 (by decide)).trans g,(e 6 (by decide)).trans f,(e 7 (by decide)).trans p,?_⟩
  intro j
  rw [Nat.add_assoc,west,plug,Rec.concat,if_neg (by omega),show 8+j-8=j by omega]

theorem finite (a : α → Bool) (u : Tally.Program α) (r : Formula α) (d : Fin 4) (y : Bool) :
    let x := board a u r (plug d y Switch.zero)
    ∀z : Int, 0<z ∨ z≤-↑(boundary u r+8:Nat) → x z=false := by
  intro x z h
  rcases h with h|h
  · exact east _ _ _ _ _ h
  obtain ⟨j,rfl⟩ : ∃j : Nat,z= -↑(boundary u r+8+j:Nat) :=
    ⟨(-z).toNat-(boundary u r+8),by omega⟩
  exact ((layout u r).2 a d y Switch.zero).2.2.2.2.2 j

end Field.Pair.Prime.Epoch.Half.Memory.Indexed
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
