import Rule30.ForwardLoomValveRow

/-! All-tick retention of the relevant upper interval, the actual low
pair and an unbounded number of rejected 0010 contacts. -/
namespace Rule30.ForwardLoom.Valve
open Rotor.Front.Pair.Compass.Queue.Flare
open Relay (depth tape)

theorem retained (m : Nat) (b : Bool) (u : Nat) (hu : u≤depth m+12)
    (i : Int) (hi : -134≤i) :
    run (code.row (tape m b)) u i=run (Relay.code.row (tape m b)) u i := by
  rw [placed]
  apply untouched
  dsimp [ray,delay]
  omega

theorem missAt (m : Nat) (b : Bool) (k : Nat) (a : k≤16+19*depth m) :
    let x := code.row (tape m b)
    pulse (run x (11*k+1)) ∧ ¬lit (run x (11*k+1)) := by
  let u := 11*k+1
  have field (t : Nat) (ht : t≤u) :
      Clear (run (Relay.code.row (tape m b)) t) (delay (depth m)-t) := by
    have no (s : Nat) (hs : s<t+27) : ¬lit (run (Relay.code.row (tape m b)) s) := by
      cases b with
      | true => exact (Relay.firstHit m).2 _ (by dsimp [u] at ht;omega)
      | false => exact fun h => Relay.suppressed m ⟨s,(Prefix.fires _).mpr h⟩
    intro i hi
    rw [rail (start m b) (by decide) _ no _ hi,plain]
    apply same
    dsimp [delay]
    dsimp [u] at ht
    omega
  rw [placed,initial]
  change pulse (run _ u) ∧ ¬lit (run _ u)
  rw [countdown (by dsimp [delay,u];omega) (fun s hs => field s (by omega))]
  exact rejected (field u (by omega)) (by dsimp [delay,u];omega) (by dsimp [delay,u];omega)

theorem contact (m : Nat) :
    firstLow (code.row (tape m true)) (site 0) (16+19*depth m) := by
  have eq (j : Nat) (a : j≤16+19*depth m) :
      Rotor.Front.Pair.Compass.Queue.Flare.low (code.row (tape m true)) (site 0) j ↔
      Rotor.Front.Pair.Compass.Queue.Flare.low (Relay.code.row (tape m true)) (site 0) j := by
    rw [placed,Rotor.Front.Pair.Compass.Queue.Flare.low,Rotor.Front.Pair.Compass.Queue.Flare.low,
      untouched m true _ _ (by dsimp [ray,delay,site];omega),
      untouched m true _ _ (by dsimp [ray,delay,site];omega)]
  exact ⟨(eq _ (by omega)).mpr (Relay.firstContact m).1,
    fun j hj g => (Relay.firstContact m).2 j hj ((eq j (by omega)).mp g)⟩

end Rule30.ForwardLoom.Valve
