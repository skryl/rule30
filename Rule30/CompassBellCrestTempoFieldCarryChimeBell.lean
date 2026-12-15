import Rule30.CompassBellCrestTempoFieldCarryChimePair

/-! The twin oscillator has no preliminary interval. Its raw
reporting column starts on its least cycle at tick zero. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Chime
open Pulse (Word)
open Recur
open Recur.Tag (z data pad tail piece guide fill input stage first second begin block bias phase reg blocks)

open Rule30.HiddenTile
open Two.Feedback.Five

theorem twinMenu (j : Nat) : menu [false] (j+3)=menu [false] j := by
  cases j with
  | zero => rfl
  | succ j => exact periodMenu _ _ (by simp)

theorem reset (s : Bool) : Recur.Loaded (menu [false]) 0 (run (row s) 447663) ∧
    run (row s) 447663 0=s := by
  have g := (activated (menu [false]) s).1.live 3
  rw [(activated _ _).2] at g
  have r : Recur.ground (menu [false]) 3=Recur.ground (menu [false]) 0 :=
    Guarded.repeated (p:=stream (menu [false])) (k:=3) (i:=0)
      (fun j _ => congrArg turn (twinMenu j))
  rw [Recur.Loaded,r] at g
  exact ⟨g.1,g.2.trans (by cases s <;> rfl)⟩

theorem synchronized (w : Word) (x y : Row)
    (g : Recur.Loaded (menu w) 0 x) (h : Recur.Loaded (menu w) 0 y)
    (e : x 0=y 0) (t : Nat) : run x t Oak.station=run y t Oak.station := by
  let k := t/period
  let i := t%period
  have f := g.live k
  have q := h.live k
  have p := Recur.compare f.1.covered q.1.covered (t:=i) (by unfold i period;omega)
  rw [f.2,q.2,e] at p
  rw [show t=period*k+i by unfold i k period;omega,run_add,run_add]
  exact Classical.byContradiction (fun u => (p.mp u).2 rfl)

theorem bell (s : Bool) (t : Nat) :
    run (row s) (t+447663) Oak.station=run (row s) t Oak.station := by
  rw [Nat.add_comm,run_add]
  exact synchronized [false] _ _ (reset s).1 (activated (menu [false]) s).1
    ((reset s).2.trans (oneBit s).1.symm) t

theorem leastTwin (s : Bool) (d : Nat) (p : 0<d)
    (h : ∀t,run (row s) (t+d) Oak.station=run (row s) t Oak.station) : 447663≤d :=
  exactPeriod [false] s 0 d p (fun t _ => h t)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Chime
