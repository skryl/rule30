import Rule30.CyclicScanHornRepairLand

/-! The ordinary alarm proof only uses the post-spin flight. This is also sufficient for an edited packet, so the same blank and rhythm tests work without a reset or blind interval. -/
namespace Rule30.CyclicScan.HornRepair
open HiddenTile.Holly
open HiddenTile.Holly.Home.Nine hiding yes blank
open Rotor.Front.Pair.Compass.Siren (flag Burst)
open Key Mode Edit Test
set_option Elab.async false

open HiddenTile
open HiddenTile.Holly.Home (cold)
open Recurrent (frame)
open Fir (view)
open Rotor.Front.Pair.Compass (stock bit)
variable {x y : Row} {o : Op} {i : Phase}

theorem Flying.quiet (g : Flying x y o i) (t : Nat) (l : 700≤t) (u : t<710) :
    run x t sensor=false := by
  have q := o.bound
  have a := (sent (y:=cold (arm 1031 (batch (landing o.alt) (load o.post y))))
    (show Flight _ _ _ _ _ from g).2).base
  let r := t-13*(cost o.pre+19)
  let j := sensor+6*↑(cost o.pre+19:Nat)
  have e : run (frame (frame x (cost o.pre)) 19) r j=run (fun _ => false) r j := by
    apply light_cone
    intro k b c
    unfold j sensor r at b c
    rw [a _ (by omega),cold,if_neg (by omega)]
  have b (n : Nat) (j : Int) : run (fun _ => false) n j=false := by
    induction n generalizing j with
    | zero => rfl
    | succ n ih => rw [run,Rule30.step,ih,ih,ih];rfl
  rw [b,←Recurrent.frame_add] at e
  rw [show t=13*(cost o.pre+19)+r by unfold r;omega,resumed]
  exact e

theorem Flying.listen (g : Flying x y o i) (t : Nat) (l : t≤9500) :
    run x (952+t) sensor=heard o i t := by
  have q := o.bound
  let r := 65-13*cost o.pre+t
  let j := (-115:Int)+6*↑(cost o.pre)
  have a := (Flight.launching g).free.hears (j:=j) (t:=r)
    (by unfold rail r j;omega) (by unfold j;omega)
  rw [Home.Nine.start,Fir.view_run,view,←run_add] at a
  rw [show 952+t=13*cost o.pre+(887+r) by unfold r;omega,resumed,
    show sensor+6*↑(cost o.pre)= -754+j by unfold sensor j;omega,a,heard]
  have d : (j= -85 ∧ apply o.pre i=0 ∧ r=486) ↔ (active o i ∧ t=486) := by
    unfold active j r
    constructor
    · rintro ⟨b,c,e⟩; exact ⟨⟨by omega,c⟩,by omega⟩
    rintro ⟨⟨b,c⟩,e⟩; exact ⟨by omega,c,by omega⟩
  simp only [d]
  split
  · rfl
  rw [stock,rhythm]
  apply bit.same
  unfold j r
  omega

end Rule30.CyclicScan.HornRepair
