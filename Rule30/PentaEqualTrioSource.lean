import Rule30.PentaEqualLoss
import Rule30.PentaEqualPeriod
import Rule30.TideTrioLane

/-! The two later sites are actual highs on all three active
canonical runs, on the same ray as the original generated head.
No marker is inserted at either site. -/
namespace Rule30.Penta.Equal.Trio
open Rotor.Front.Pair.Compass
open Queue.Flare
open Watched.Control.Motion.Vault (Ray.walk)
open Retry (issue sourceSite)
open Tidepool (Edit)
open Pin.Passage (Verdict)
open TideKernel.Trio (short long)
open TideKernel.Cursor (skip)
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000
variable {x y f g b : Bool}

theorem literal (x y : Bool) (t : Nat) :
    Retry.carrier x y t=(Ray.walk (bits x y) (t%2048)).testBit 9 := by
  have e := Retry.cycle x y (t%2048) (t/2048)
  rw [Nat.mod_add_div] at e
  rw [e,Retry.carrier,
    show (5309148:Int)+↑(t%2048:Nat)= -27+↑(t%2048:Nat)+Retry.shift by
      rw [Retry.geometry.2.1];omega,
    Retry.retained _ _ _ _ (by omega)]
  exact (cropped x y).run (t%2048) 9

theorem checks (h : (x || y)=true) :
    (Ray.walk (bits x y) ((issue x y+short)%2048)).testBit 9=true ∧
    (Ray.walk (bits x y) ((issue x y+short+long)%2048)).testBit 9=true := by
  cases x <;> cases y
  · contradiction
  all_goals decide +kernel

theorem physical (h : (x || y)=true) :
    run (Retry.row x y) (issue x y) (Retry.whereAt x y)=true ∧
    run (Retry.row x y) (issue x y+short) (Retry.whereAt x y+↑short)=true ∧
    run (Retry.row x y) (issue x y+short+long) (Retry.whereAt x y+↑short+↑long)=true := by
  refine ⟨Retry.repeats h 0,?_⟩
  have e : Retry.whereAt x y=5309148+↑(issue x y) := by
    rw [Retry.whereAt,sourceSite,Retry.geometry.2.2.1];omega
  have q := checks h
  rw [←literal,←literal] at q
  unfold Retry.carrier at q
  simp only [e,Int.natCast_add,Int.add_assoc] at *
  exact q

theorem recurring (h : (x || y)=true) (n : Nat) :
    Retry.carrier x y (issue x y+2048*n)=true ∧
    Retry.carrier x y (issue x y+short+2048*n)=true ∧
    Retry.carrier x y (issue x y+short+long+2048*n)=true := by
  rw [Retry.cycle,Retry.cycle,Retry.cycle]
  have e : Retry.whereAt x y=5309148+↑(issue x y) := by
    rw [Retry.whereAt,sourceSite,Retry.geometry.2.2.1];omega
  have q := physical h
  unfold Retry.carrier
  simp only [e,Int.natCast_add,Int.add_assoc] at *
  exact q

theorem room (x y : Bool) :
    issue x y+short+long+skip (issue x y+short+long)≤165904 ∧ 19≤sourceSite x y := by
  cases x <;> cases y <;> decide +kernel

end Rule30.Penta.Equal.Trio
