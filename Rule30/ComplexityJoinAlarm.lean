import Rule30.ComplexityJoinReceiver
import Rule30.ComplexityJoinCost
import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCappedLayout

/-!
A fixed 15-site alarm for arbitrary five-state programs with
irreversible transitions. The prepared row has fixed periodic
backgrounds and positive input pins. Observe it at all times.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
namespace Field.Pair.Prime.SelectMap.Receiver
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)
open Rule30.Complexity.Positive (Pin)
set_option maxHeartbeats 4800000
set_option maxRecDepth 9800
set_option Elab.async false
variable {α : Type} (v : α → Bool) (w : Script α)

open Rotor.Cap (detector)
open HiddenTile.Restart (Past)

def stencil := Capped.stencil (ray w) (wall w) (limit w) (epochs w)
def board : Row := fun i=>Rule30.Complexity.Positive.load v (stencil w i)
def stop := Capped.stop (epochs w)
def bound := 10984+Rotor.Terminal.origin (wall w) 2

theorem projects : board v w=Capped.board (seed v w) (wall w) (limit w) (epochs w) :=
  funext fun j=>(Capped.projection _ _ _ _ _ j (fun i=>(copied v w i).symm)).symm

theorem fixed : Past (board v w) (-4*↑(stop w)) ∧
    ∀i : Int,↑(bound w)<i → board v w i=false := by
  rw [projects]
  exact ⟨Capped.west _ _ _ _,fun i h=>Capped.east _ _ _ _ i (by unfold bound at h;omega)⟩

theorem installed : Capped.Ready (seed v w) (wall w) (rank v w) (limit w) :=
  ⟨by unfold wall;omega,(ready v w).1,(ready v w).2,included v w⟩

theorem early : rank v w≤4*epochs w+8 ↔ execute v w 2≠2 := by
  unfold rank result Amplifier.test
  by_cases e : execute v w 2=2 <;> simp [e]

theorem alarm : detector.eventually (board v w) ↔ execute v w 2≠2 := by
  rw [projects]
  exact (Capped.alarm (installed v w) (epochs w)).trans (early v w)

theorem first (e : execute v w 2≠2) :
    ∃t,t+48=stop w ∧ detector.fires (Rule30.run (board v w) t) ∧
      ∀s<t, ¬detector.fires (Rule30.run (board v w) s) := by
  rw [projects]
  have u := (early v w).mpr e
  have h := Capped.fires (installed v w) u
  refine ⟨_,?_,h.2⟩
  unfold stop Capped.stop Capped.clock Rotor.Terminal.date
  unfold rank at *
  omega

theorem resources : stop w≤67486+23588*w.length ∧ bound w≤38122+11914*w.length := by
  have h := adjust w
  have p : pad w<20 := Nat.mod_lt _ (by decide)
  have u := cost w
  unfold stop Capped.stop bound Rotor.Terminal.origin wall
  omega

def classify (yes : Fin 5 → Bool) : Fin 5 → Fin 5 :=
  fun i => if yes i then 3 else 2

def test (yes : Fin 5 → Bool) : Branch α := ⟨.z,classify yes,classify yes⟩

theorem recognize (l : List (Branch α)) (yes : Fin 5 → Bool) :
    detector.eventually (board v (program (l++[test yes]))) ↔ yes (run v l 2)=true := by
  have a (i : Fin 5) : run v (l++[test yes]) i=classify yes (run v l i) := by
    induction l generalizing i with
    | nil => rfl
    | cons q l ih => exact ih _
  rw [alarm,computes,a,classify]
  cases yes (run v l 2) <;> decide

theorem linear (l : List (Branch α)) (yes : Fin 5 → Bool) :
    let s := program (l++[test yes])
    stop s≤67486+23588*6840*(l.length+1) ∧ bound s≤38122+11914*6840*(l.length+1) := by
  have p := resources (program (l++[test yes]))
  have u := program_size (l++[test yes])
  simp only [List.length_append,List.length_singleton] at u
  dsimp only
  omega

end Field.Pair.Prime.SelectMap.Receiver
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
