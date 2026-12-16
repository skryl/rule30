import Rule30.PentaTollSwiftRay
import Rule30.PentaTollSwiftHold
import Rule30.PentaTollSwiftRepeatPort

/-! The diagnostic applies to every actual open pickup of Swift
and to every noninitial group of the protected three-use station. -/
namespace Rule30.Penta.Toll.Swift.Ray
open Rule30.Two.Feedback hiding period
open Rule30.HiddenTile.Holly.Home (period)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

variable {x : Row}

theorem swift {p : Program} (h : Fits x p) (j : Nat) (l : (p j).admit=true) :
    Cut (run x (length*(j+1)-344-12)) := by
  have g := Port.sent (c:=p j) (a:=pair x p j) (y:=supply p (j+1)) (h.live j).installed l
  have e := cut (x:=run (run x (length*j)) period) (q:=(p j).next (pair x p j)) g.set
  rw [←run_add,←run_add,show length*j+(period+69181)=length*(j+1)-344-12 by
    unfold length period;omega] at e
  exact e

theorem standard {p : Program} (h : Fits x p) (j : Nat) (l : (p j).admit=true)
    (y : Row) (b : Same (run x (69534*(j+1)-63)) y (69540*((j:Int)+1)-62)) :
    run x (length*(j+1)-344) 220=run y ((length*(j+1)-344)-(69534*(j+1)-63)) 220 :=
  invisible (swift h j l) (by unfold length;omega) (fun _ a => b _ (by unfold length at a;omega))

theorem held {p : Hold.Program} (h : Hold.Fits x p) (g : Nat) (b : 0<g) :
    Cut (run x (417222*g-344-12)) := by
  let j := 3*g-1
  have e : Hold.fresh (j+1)=true := by rw [Hold.fresh,decide_eq_true_eq];unfold j;omega
  let a := Hold.pair x p j
  let z := run x (length*j)
  let y := Hold.supply p (j+1)
  have w : Carries (Hold.lead p j) (Hold.face p j a) ((p j).mode.second.addr a) :=
    Hold.carries _ _ _
  have u : Five.Held (run z period) (Hold.mid p j y) ((p j).mode.second.addr a) :=
    w.round (h.live j).installed
  have d : Carries (Hold.last p j) ((p j).mode.second.addr a) (Hold.dest p j a) :=
    (p j).mode.second.carries (Hold.dest p j) a
  rw [Hold.mid,if_pos e] at u
  have k := d (y:=gate (Eye.flight y)) u
  rw [Hold.dest,if_pos e] at k
  have a' := egress (y:=Eye.flight y) k
  rw [more] at a'
  have r := cut (x:=run z period) (q:=(p j).next a) (Eye.Boarding.takeoff a').set
  rw [←run_add] at r
  unfold z at r
  rw [←run_add,show length*j+(period+69181)=417222*g-344-12 by
    unfold length period j;omega] at r
  exact r

theorem boundary {p : Hold.Program} (h : Hold.Fits x p) (g : Nat) (b : 0<g)
    (y : Row) (e : Same (run x (208610*g-65)) y (208612*(g:Int)-60)) :
    Hold.sample x g=run y ((417222*g-344)-(208610*g-65)) 220 := by
  rw [Hold.sample,if_neg (by omega)]
  exact invisible (held h g b) (by omega) (fun _ a => e _ (by omega))

end Rule30.Penta.Toll.Swift.Ray
