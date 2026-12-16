import Rule30.TrackBoundaryAlarm

namespace Rule30.TrackBoundary
open Ruler (frame)
open Rotor.Front.Pair.Compass.Queue
open TrackChime.Cycle (delta search bound returns)
open ForwardLoom.B75
set_option Elab.async false
variable {x y : Row} {R p n t i j k : Nat} {d a : Int}

/-- An alternating western controller ends in a single high on the east.
Its half-line returns every tick. The moving period is exactly two. -/
def edge : Row := fun i => decide (i≤0 ∧ i%2=0)
def edgeOdd : Row := fun i => decide ((i<0 ∧ i%2=1) ∨ i=0)

theorem edgeWest : West edge 1 := by
  refine ⟨by decide,fun i h => ?_⟩
  change step edge i=edge i
  simp only [step,localRule,edge]
  by_cases u : i%2=0
  · simp [u,show (i-1)%2≠0 by omega,show i≤0 by omega]
  · simp [u,show (i-1)%2=0 by omega,show (i+1)%2=0 by omega,
      show i+1≤0 by omega,show i-1≤0 by omega]

private theorem logic : ∀a b c d : Bool,(a ^^ (b || c))=d ↔ ((a=true ↔ ¬(b=true ∨ c=true)) ↔ d=true) := by decide

theorem edgeCycle : frame edge 2=edge := by
  have a : frame edge 1=edgeOdd := by
    funext i
    change step edge (i+1)=edgeOdd i
    simp only [step,Int.add_sub_cancel,localRule,edge,edgeOdd]
    rw [logic];simp only [decide_eq_true_eq];omega
  rw [show 2=(1:Nat)+1 by rfl,Ruler.add,a]
  funext i
  change step edgeOdd (i+1)=edge i
  simp only [step,Int.add_sub_cancel,localRule,edge,edgeOdd]
  rw [logic];simp only [decide_eq_true_eq];omega

end Rule30.TrackBoundary
