import Rule30.CompassTrip

/-!
The station at 149 takes one raw physical bit. Its left preparation
contains only the instructions. Everything strictly to its right is
free. At the selected return time, the same station holds the updated
bit and the next preparation, and is ready to run again.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Port.Trip
open Motion (Tape Left)
open Wake.Write (Command)
open Ruler

def Station (w : Tape) (x : Row) := Left x 148 (arm w)

variable {x : Row} {w : Tape} {n : Nat} {o : Command}

theorem Station.enter (h : Station w x) : Ready (x 149).toNat w (run x 838) := by
  have a := boot (j:=149) h
  rw [resumed,show (149:Int)-149=0 by decide,
      show shift (run x 838) 0=run x 838 by funext i;rw [shift,Int.add_zero]] at a
  exact a

theorem ok (b : Bool) : Relay.positive b.toNat=b := by cases b <;> decide

theorem Station.step (h : Station (load n o w) x) :
    Station w (run x (duration n)) ∧
    run x (duration n) 149=o.result (x 149) := by
  have a : Active n o (x 149).toNat w (run x 838) := h.enter
  have e := a.gate.2.2.2
  rw [ok] at e
  rw [show duration n=838+steps n by unfold steps duration;omega,run_add]
  exact ⟨a.left,e⟩

theorem Station.signal (h : Station (load n o w) x) :
    let b := x 149
    let j : Int := -121+82*n
    let k := site n
    run x (1769+820*n) j=(!b) ∧
    run x (4079+1050*n) (k-1)=true ∧ run x (4079+1050*n) k=false ∧
    run x (4079+1050*n) (k+1)=(!b) ∧ run x (4080+1050*n) k=b ∧
    run x (6939+2020*n) 148=(o.datum ^^ o.replace) ∧
    run x (6939+2020*n) 149=o.replace ∧ run x (6939+2020*n) 150=b ∧
    run x (duration n) 149=o.result b := by
  have a : Active n o (x 149).toNat w (run x 838) := h.enter
  have m := (marker (n:=n) a).1
  obtain ⟨u,v,d,e⟩ := receipt (n:=n) a
  obtain ⟨i,j,k,_⟩ := a.gate
  have neg (b : Bool) : decide (b.toNat=0)=(!b) := by cases b <;> decide
  dsimp only
  rw [neg] at m d
  rw [ok] at e k
  rw [show 1769+820*n=838+time n by unfold time;omega,
      show 4079+1050*n=838+gate n by unfold gate;omega,
      show 4080+1050*n=838+(gate n+1) by unfold gate;omega,
      show 6939+2020*n=838+(6101+2020*n) by omega,run_add,run_add x 838 (gate n),
      run_add x 838 (gate n+1),run_add x 838 (6101+2020*n)]
  exact ⟨m,u,v,d,e,i,j,k,h.step.2⟩

theorem Station.change (h : Station (load n o w) x) (b : Bool) :
    Station w (run (applyBit x 149 b) (duration n)) ∧
    run (applyBit x 149 b) (duration n) 149=o.result b := by
  have a : Station (load n o w) (applyBit x 149 b) := by
    intro d
    rw [applyBit,if_neg (by omega)]
    exact h d
  have e := a.step
  rwa [show applyBit x 149 b 149=b by rw [applyBit,if_pos rfl]] at e

end Rule30.Rotor.Front.Pair.Compass.Port.Trip
