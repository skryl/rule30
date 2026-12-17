import Rule30.CounterSpreadWord
import Rule30.RecurrentStationControl

/-!
On the same run as the higher writes, an arbitrary pair of adjacent
fixed sites distinguishes each pair of equal-length input messages
arbitrarily late. This requires comparing histories.
-/
namespace Rule30.CounterSpread.Load
open Carrier Clock Counter Fanout Recurrent.Station

variable {w v : List Bool} {s : Int} {t : Nat}

theorem disagrees (e : w.length=v.length) (d : w≠v) (t : Nat) :
    ∃ i : Int, 0≤i ∧ i<width w.length ∧ ray (row w) t i ≠ ray (row v) t i := by
  apply Classical.byContradiction
  intro a
  apply d
  apply storedWord e t
  intro i l
  by_cases z : i<0
  · rw [((west w).after t).blank i z,((west v).after t).blank i z]
  exact Classical.byContradiction (fun f => a ⟨i,by omega,by omega,f⟩)

theorem station (e : w.length=v.length) (d : w≠v)
    (u : (width w.length:Int) ≤ s+t+1) :
    ∃ r : Nat, r≤(s+t).toNat ∧
      port (run (row w) (t+r)) s ≠ port (run (row v) (t+r)) s := by
  obtain ⟨i,l,h,g⟩ := disagrees e d t
  unfold ray at g
  obtain ⟨r,b,x⟩ := difference (s:=s) g (by omega)
  exact ⟨r,by omega,x⟩

end Rule30.CounterSpread.Load
