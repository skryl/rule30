import Rule30.HiddenTileDrumCoast

/-! A displaced contact cannot bypass the cold cone. The lower
bound uses the actual time elapsed before a head is consulted. -/
namespace Rule30.HiddenTile.Drum
open Rotor.Front.Pair.Compass.Pulse (Word)
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Age (Run current)

variable {x y : Row} {a : Path} {r : Int} {t d : Nat}

theorem delay {p : Nat} (h : Until x a (t+d)) (rev : Reverses x r p)
    (agree : ∀ i<r+↑t, y i=run x t i)
    (changed : run y d (a (t+d))≠run x (t+d) (a (t+d))) :
    t<p+79*d+57 := by
  by_cases l : r≤↑(a (t+d))-↑(t+d)
  · have z := (h.flip rev l).1
    omega
  have g := h.clearance rev (by omega)
  apply Nat.lt_of_not_ge
  intro quick
  apply changed
  rw [run_add]
  exact light_cone (fun i _ hi => agree i (by omega))

variable {k u : Nat} {w v : Word} {p : CTS.Program} {c : Fast.Clock}

theorem relayed (g : Run p c 0 k u) (e : c.E=launch 0 w)
    (l : w.length≤k) (b : current p w k=true::v) (h : Until c.x a (c.P*u+d))
    (agree : ∀ i<c.tap (3*k+1)+↑(c.P*u), y i=run c.x (c.P*u) i)
    (changed : run y d (a (c.P*u+d))≠run c.x (c.P*u+d) (a (c.P*u+d))) :
    2*(c.P*u)<237*d+171 := by
  have z := delay h (reversal c (3*k+1)) agree changed
  rw [Nat.pow_succ,←Nat.mul_assoc] at z
  have a0 := g.edge e
  unfold Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Age.edge at a0
  rw [b] at a0
  have q := Nat.pow_le_pow_right (by decide : 0<(2:Nat)) (by omega : 3*k≤3*(k+v.length))
  have y := Nat.mul_le_mul_left c.P (by have := age a0 l;omega : 6*2^(3*k)≤u)
  rw [Nat.mul_left_comm] at y
  omega

end Rule30.HiddenTile.Drum
