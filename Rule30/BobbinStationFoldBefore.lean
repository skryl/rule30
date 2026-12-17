import Rule30.BobbinStationFoldWatch

/-! Temporal exclusion of an earlier invert watch at the incoming edge. -/
namespace Rule30.Quad.Command.BobbinStation.Bank.Fold
open Flight (Blank)
open Home (back negative row matchBits)
open Packet (Has agree)
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

def scan (p q : Bool) (n : Nat) :=
  agree 40 (back p q n >>> n) (signal .invert false)

private theorem none : ∀ p q, ∀ i : Fin 56, scan p q (i.val+1)=false := by
  decide +kernel

variable {x : Row} {d : Nat} {p q : Bool}

theorem early (h : Blank x (62-↑d)) (a : run x d=Home.row p q)
    (t : Nat) (lt : t<d) : ¬(watch .invert false).fires (run x t) := by
  intro z
  have v : Has (run x t) (-33) 40 (signal .invert false) := triggered.mp z
  have j : run x t 6=true := (v 39 (by decide)).symm
  by_cases u : d-t≤56
  · have g := negative h a (d-t) (by omega)
    rw [Nat.sub_sub_self (by omega : t≤d)] at g
    have w : Has (run x t) (-33) 40 (back p q (d-t) >>> (d-t)) := by
      intro i hi
      rw [Nat.testBit_shiftRight,g _ (by omega)]
      congr 1
      omega
    have r : scan p q (d-t)=true := matchBits w v
    have n := none p q ⟨d-t-1,by omega⟩
    dsimp only at n
    rw [show d-t-1+1=d-t by omega,r] at n
    contradiction
  rw [h.later t _ (by omega)] at j
  contradiction

end Rule30.Quad.Command.BobbinStation.Bank.Fold
