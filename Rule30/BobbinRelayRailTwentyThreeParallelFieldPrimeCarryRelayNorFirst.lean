import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayNorRead
import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayNorScan
import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayFirst

/-!
Every operation can be observed as the first report at its own fixed
station. The patch, detector and schedule-independent prefix test are
shared with the inhibit relay. No absence claim is made after a hit.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

namespace Field.Pair.Prime.SixPulse.Command.Nor.Initial
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Rule30.Complexity
open Positive (Plan Pin)
open Command.Start (lookup)

variable {α : Type}

def station (u : Tally.Program α) (j : Nat) : Int := -↑(wall u)-216-324*↑j

theorem hear (a : α → Bool) (u : Tally.Program α) (p : Plan α) (j t : Nat) :
    Monitor.Heard (Rule30.run (board a u p)) t (station u j) ↔
      Monitor.Event (steps (seed a u p) (2+t)) (wall u+215+(2+t)+324*j) := by
  have f := natural (steps (seed a u p) 2) t
  have e := room u
  rw [steps_add _ 2]
  apply exists_congr
  intro b
  apply exists_congr
  intro d
  rw [station,show -↑(wall u)-216-324*↑j=
      (↑t:Int)-↑(wall u+215+(2+t)+324*j:Nat)+1 by omega]
  exact f.view (by omega) _

theorem first (a : α → Bool) (u : Tally.Program α) (p : Plan α) (j : Nat)
    (c : Tally.total a u%27=0) :
    let v := Rule30.run (board a u p)
    let T := time a u j+455
    let b := state a p (index a u j)
    let d := Positive.load a (lookup p (index a u j))
    (∀t<T,¬Monitor.Heard v t (station u j)) ∧
    View v T (station u j) (Monitor.packet (!b) d) := by
  have e := (align a u).2.trans c
  have g := (date a u).1
  rw [tick,e] at g
  dsimp only
  constructor
  · intro t l
    rw [hear]
    have k := (fixed u).2
    exact Detector.before (room u) (raw a u p) e (by unfold count;omega)
      (by unfold time at l;omega)
  have y := rayRoom a u
  have h := Detector.respond (by omega) (visit a u p j)
  have v := (natural (steps (seed a u p) 2) (time a u j)).next 455
  have l := atRay a u j
  rw [place,site,c] at l
  have r := (v.view (by omega : 2≤ray (wall u) (count a u)+1092*j+670) _).mpr h
  rw [show (↑(time a u j+455:Nat):Int)-↑(ray (wall u) (count a u)+1092*j+670:Nat)+1=
      station u j by unfold station;omega,selected a u p j] at r
  exact r

theorem read (a : α → Bool) (u : Tally.Program α) (p : Plan α) (j : Nat)
    (c : Tally.total a u%27=0) :
    let v := Rule30.run (board a u p)
    let T := time a u j+455
    let z := station u j
    (∀t≤T,Monitor.Heard v t z ↔ t=T) ∧
    v (T+14) (z+15)=state a p (index a u j) ∧
    v (T+16) (z+16)=state a p (index a u (j+1)) := by
  intro v T z
  obtain ⟨earlier,h⟩ := first a u p j c
  have r := (Monitor.cells h).1
  rw [Bool.not_not] at r
  refine ⟨?_,r,?_⟩
  · intro t l
    rcases Nat.eq_or_lt_of_le l with h'|h'
    · subst t
      exact iff_of_true ⟨_,_,h⟩ rfl
    exact iff_of_false (earlier t h') (by omega)
  have g := (run a u p j).raw
  have d : z+16=place a u j-198 := by unfold z station place site;rw [c];omega
  rw [d,show index a u (j+1)=index a u j+1 by unfold index;omega,state_succ]
  exact g

end Field.Pair.Prime.SixPulse.Command.Nor.Initial

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
