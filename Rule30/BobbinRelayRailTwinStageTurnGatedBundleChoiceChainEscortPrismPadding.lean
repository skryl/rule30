import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortPrismSource

/-!
Pad the label set so that the reflected point lands on an exact frame.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Escort.Prism
open Two.Residue (Machine)
open Balanced (scale beat)
open Flow.Paths (Point tap localStep)
open Spine (Growing)
open Beacon (Valid)
open Two.Ray (Table)
open Dwell (Supported ready lane key delay frame hit strike atSlot span beta base charge tape cost frames place distance length origin initialFrame pin)

open Two.Ray (Label)
variable {m : Nat}

def extend (b : m<12343) (q : Label m) : Label 12342 :=
  ⟨q.val,Nat.lt_of_lt_of_le q.isLt b⟩

def cut (m : Nat) (q : Label 12342) : Label m :=
  ⟨min m q.val,by omega⟩

def expand (b : m<12343) : Two.Instr (Label m) → Two.Instr (Label 12342)
  | .incX q => .incX (extend b q)
  | .incY q => .incY (extend b q)
  | .decX n z => .decX (extend b n) (extend b z)
  | .decY n z => .decY (extend b n) (extend b z)
  | .halt => .halt

def enlarged (b : m<12343) (u : Table m) : Table 12342 := fun q => expand b (u (cut m q))

def lifted (b : m<12343) (v : Two.Ray.State m) : Two.Ray.State 12342 :=
  ⟨extend b v.pc,v.x,v.y⟩

theorem recover (b : m<12343) (q : Label m) : cut m (extend b q)=q := by
  apply Fin.ext
  dsimp only [cut,extend]
  have := q.isLt
  omega

theorem liftedStep (b : m<12343) (u : Table m) (v : Two.Ray.State m) :
    Two.step (enlarged b u) (lifted b v)=lifted b (Two.step u v) := by
  simp only [Two.step,lifted,enlarged,recover]
  cases u v.pc <;> simp only [expand] <;> split <;> rfl

theorem liftedStop (b : m<12343) (u : Table m) (v : Two.Ray.State m) :
    Two.stopped (enlarged b u) (lifted b v) ↔ Two.stopped u v := by
  simp only [Two.stopped,lifted,enlarged,recover]
  cases u v.pc <;> simp [expand]

theorem enlargedCorrect (b : m<12343) (u : Table m) (v : Two.Ray.State m) :
    Halts (Two.step (enlarged b u)) (Two.stopped (enlarged b u)) (lifted b v) ↔
      Halts (Two.step u) (Two.stopped u) v := by
  have e (k : Nat) (v : Two.Ray.State m) :
      iterateSource (Two.step (enlarged b u)) (lifted b v) k=
        lifted b (iterateSource (Two.step u) v k) := by
    induction k generalizing v with
    | zero => rfl
    | succ k ih => rw [iterateSource,liftedStep,ih,iterateSource]
  simp only [Halts,e,liftedStop]

end Escort.Prism

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
