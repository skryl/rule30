import Rule30.TrackSpoolDuoPathBitmap
import Rule30.TrackSpoolDuoPathScope
import Rule30.LampStopBankDualCause

/-! An intervention on a physical western bitmap cell may change the
judge's answer. It cannot reach the two eastern strips, which move
away at the edge speed. This rules out a causal interpretation of
agreement between the two executions. -/
namespace Rule30.TrackSpool.Duo.Twins.Path.Joint
open DoubleRelay.Bobbin Track
open Weave.Counter (Program)
open LampStop Bank
open Grid.Revisit.PhaseCounter
set_option Elab.async false
set_option maxHeartbeats 500000

theorem beyond (x : Row) (m j t : Nat) :
    Agree (Dual.altered x m j t) (run x t) t (Bank.cut m) := by
  intro i h
  unfold Dual.altered Dual.trial
  split
  · rfl
  rename_i k
  let d := Dual.tick (2*j)
  have f : d≤t := Nat.le_of_not_gt k
  have e : run x t=run (run x d) (t-d) := by rw [←run_add,Nat.add_sub_of_le f]
  rw [e]
  have l : Dual.site m (m-(2*j+1))<Bank.cut m+↑d := by
    unfold d Dual.tick Dual.site Bank.cut Bank.port Bank.width Wheel.origin
    omega
  apply light_cone
  intro r a _
  change i-↑(t-d)≤r at a
  rw [Wheel.Edit.flip,HiddenTile.Cascade.set,if_neg (by omega)]

variable {n : Nat} (p : Program (Fin n)) (q : Fin n) (u v : Twin.Bank)

theorem safe (x : Row) (j t : Nat) :
    Agree (Dual.altered x (Dual.count u v) j t) (run x t) t
      (anchor p q u.length v.length-↑(extent p q (symbols q u v).length)) := by
  apply (beyond x (Dual.count u v) j t).mono
  rw [size]
  unfold anchor Dual.count
  dsimp only
  omega

theorem unchanged (j i : Nat) :
    let x := row p q u v
    let y := Dual.altered x (Dual.count u v) j
    let z := anchor p q u.length v.length
    let m := (symbols q u v).length
    let t := Path.date p q m i
    controls p q z m u.length t (y t) (y (t+1))=
      controls p q z m u.length t (run x t) (run x (t+1)) ∧
    screen p q z m u.length i t (y t) (y (t+1))=observe p q x z m u.length i := by
  have l : u.length<(symbols q u v).length := by rw [size];omega
  have h := safe p q u v (row p q u v) j
  exact ⟨Agree.controlsAt (h _) (h _) l,Agree.screenAt (h _) (h _) l i⟩

end Rule30.TrackSpool.Duo.Twins.Path.Joint
