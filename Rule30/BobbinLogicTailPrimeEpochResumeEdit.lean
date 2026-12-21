import Rule30.BobbinLogicTailPrimeEpochResumeBoard

/-!
Diagnostic copy only. Change the first release cell while preserving
the complete eastern program. The carried digit changes the following
operation and can reverse the subsequent physical write on ray four.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
namespace Field.Pair.Prime.Epoch.Half.Memory.Resume
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Rule30.Selector

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 12000000

variable {a s x : Tape} {n m i t : Nat} {b : Bool} {w : List Nat}

def flip (x : Tape) (n : Nat) : Tape := fun j => x j ^^ decide (j=n)

/-- Use coordinates recentered at the time of contact. -/
def copy (x : Tape) (n t : Nat) := RingScan.row (flip (steps x t) n)

theorem single (x : Tape) (n t : Nat) (j : Int) :
    copy x n t j=(Rule30.run (RingScan.row x) t (↑t+j) ^^ decide (j= -↑n)) := by
  rw [copy,RingScan.row]
  split
  · next h =>
    have u := Cascade.ahead (RingScan.row x) 0 (RingScan.blank x) t (-j) (by omega)
    rw [Cascade.frame,show (0:Int)+↑t- -j=↑t+j by omega] at u
    rw [u,decide_eq_false (by omega)]
    rfl
  rw [flip,←RingScan.run_eq,atTime,Cascade.frame,
    show (0:Int)+↑t-↑(-j).toNat=↑t+j by omega]
  simp only [show (-j).toNat=n ↔ j= -↑n by omega]

theorem experiment (l : 4≤m) (g : Clear s) (e : Weighted.total w a=2*i+b.toNat) :
    let n := base w
    let T := stamp w i
    let source := seed w a s m
    Response (view (board w a s m) n) T b b (phase i) ∧
    Response (view (copy source n T) n) 0 b (!b) (phase i) := by
  obtain ⟨_,p,h⟩ := launched s m e
  let y := steps (seed w a s m) (stamp w i)
  have u : Future (flip y (base w)) (base w) (finish b) :=
    Race.Guard.agree (by unfold base;omega) h (by
      intro j hj
      simp [flip,y,Nat.ne_of_lt hj])
  have z : Same 4 (drop (flip y (base w)) (base w)) (code (!b) (phase i)) := by
    intro r hr
    rw [←codeAt g i (!b) r hr,isolated,←p r (by omega),drop,drop,flip]
    simp only [y,show base w+r=base w ↔ r=0 by omega]
  refine ⟨gate l g e,?_⟩
  simp only [Response,copy,raw,Nat.zero_add]
  exact executeGate u z

end Field.Pair.Prime.Epoch.Half.Memory.Resume
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
