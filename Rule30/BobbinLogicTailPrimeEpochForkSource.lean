import Rule30.BobbinLogicTailPrimeEpochForkTail

/-!
A formula program in positive pins supplies the selector bit.
Only the rays through address 65 are prepared by the western
inverse. The selected and nonselected devices continue indefinitely
in the original Rule 30 history. Their initial phases are unspecified.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.EpochFork
open Rule30.Carrier (ray Agree)

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000


open TwentyThree.ArrayBit.Parallel.Field.Pair.Prime.Epoch.Half.Memory.Indexed
open Rule30.Pulse.Five (Formula)
open Rule30.Complexity
open Registers

namespace Source
variable {α : Type}
def base := row (control false) (fun _ => false)
def input (r : Formula α) := West.place r 65 base

theorem contact (r : Formula α) (v : α → Bool) :
    Holds (ray (input r v) (West.start r)) 66 (control (r.eval v)) := by
  constructor
  · intro j l
    rw [input,West.contactAt _ _ _ _ j (by omega),if_neg (by omega),base,row,if_pos (by omega)]
  intro j l
  rw [input,West.contactAt _ _ _ _ j (by omega)]
  by_cases h : j=65
  · subst j
    rw [if_pos (by decide)]
    cases r.eval v <;> decide
  rw [if_neg (by omega),base,row,if_neg (by omega),if_pos (by omega),
    show (↑j:Int).toNat=j by omega]
  have f : ∀(c : Bool) (k : Fin 65), (control false).testBit k.val=(control c).testBit k.val := by
    decide +kernel
  exact f _ ⟨j,by omega⟩

theorem finite (r : Formula α) (v : α → Bool) :
    Tail (input r v) (West.start r) 2 ∧
    (∀i : Int,57-West.delta r<i → input r v i=false) := by
  refine ⟨?_,fun i l => West.far r 65 base v i l⟩
  rw [←Nat.zero_add (West.start r)]
  apply recover
  intro k _
  rw [edge,show 2+West.start r=0+3*(16*West.count r+142) by unfold West.start;omega,
    period,Transit.Wake.start]
  exact (seed (contact r v)).left _ (by omega) |>.trans
    (congrFun (Transit.Wake.start stock) _)

theorem pins (r : Formula α) (i : Int) :
    ∃p : Positive.Pin α,∀v,input r v i=Positive.load v p :=
  West.wires r 65 base i

theorem decision (r : Formula α) (v : α → Bool) (j : Nat) :
    let t := West.start r+(108+6*j+3)
    let a := fun q k => ray (input r v) (t+q) k
    a 6 115=(a 0 115 ^^ r.eval v) ∧ a 6 121=(a 0 121 ^^ !r.eval v) := by
  dsimp only
  simp only [Nat.add_assoc (West.start r),Carrier.add (input r v) (West.start r)]
  exact operation (contact r v) j

theorem select (r : Formula α) (v : α → Bool) (m firstTime : Nat) (w : Arithmetic.Tape) :
    let pos := slot (ray (input r v) (West.start r))
    pos 0=9 ∧ pos 1=↑(address (r.eval v)) ∧
    (∀i,pos i<pos (i+1)) ∧
    ∃ q, firstTime≤q ∧ ∀ k i, i<m →
      ray (input r v) (West.start r+3*(q+2^m*k)) (pos i)=w i := by
  simp only [Carrier.add (input r v) (West.start r)]
  exact growing (contact r v) _ _ _

end Source
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.EpochFork
