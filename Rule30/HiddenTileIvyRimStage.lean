import Rule30.HiddenTileIvyRimShadow

/-! The ordinary launch and the physical one-cell intervention
both refer to the same two neighboring sites, fixed in space. -/
namespace Rule30.HiddenTile.Ivy.Rim
open Willow (Slot older encode)
open Twig (Map)
open Fir (view)
open Two.Feedback
open Two.Feedback.Five (Held)
open Alder (change)

def sensor : Int := -16846
def output (x : Row) := releaseAt (departure (run x))
def swing (x : Row) := change x 24520 (sensor+1)

variable {x y z : Row} {m : Map} {i j : Slot} {b c : Bool} {t : Nat} {a : Int}

theorem pre (g : Literal.Stage x i m z) (h : Literal.Stage y j m z) (l : t<23509) (d : a≤sensor+1) :
    run x t a=run y t a := by
  by_cases q : t<15977
  · apply light_cone
    intro k _ u
    rw [g.base _ (by unfold sensor at d;omega),h.base _ (by unfold sensor at d;omega)]
  by_cases w : t≤23353
  · have e := g.shield.same h.shield (t-15977) (by omega) (15913+a) (by unfold sensor at d;omega)
    rw [phase,phase,view,view,show 15977+(t-15977)=t by omega,
      show (-15913:Int)+(15913+a)=a by omega] at e
    exact e
  rw [show t=23353+(t-23353) by omega,run_add,run_add y]
  apply light_cone
  intro k _ u
  have e := g.shield.same h.shield 7376 (by decide) (15913+k) (by unfold sensor at d;omega)
  rwa [phase,phase,view,view,show (-15913:Int)+(15913+k)=k by omega] at e

theorem initial (g : Literal.Stage x i m z) (h : Literal.Stage y j m z) (l : t<gate) (d : a≤sensor+1) :
    run x t a=run y t a := by
  by_cases u : t<23509
  · exact pre g h u d
  let r := t-23509
  have w : r<943 ∧ 23509+r=t := by unfold r;unfold gate at l;omega
  have eq (v : Row) : run v t a=run (departure (run v)) r (15976+a) := by
    rw [departure,Fir.view_run,←run_add,view,w.2,show (-15976:Int)+(15976+a)=a by omega]
  rw [eq x,eq y]
  by_cases q : r<143
  · apply light_cone
    intro k _ e
    rw [g.fly.2.base k (by unfold sensor at d;omega),h.fly.2.base k (by unfold sensor at d;omega)]
  rw [show r=143+(r-143) by omega,run_add,run_add (departure (run y))]
  apply light_cone
  intro k _ e
  have p := g.fly.before (66+k) (by unfold sensor at d;omega)
  have v := h.fly.before (66+k) (by unfold sensor at d;omega)
  rw [view,show (-66:Int)+(66+k)=k by omega] at p v
  exact p.trans v.symm

theorem outputAt (x : Row) : output x=view (run x gate) (-16842) := by
  funext k
  rw [output,releaseAt,departure,Fir.view_run,←run_add,view,view,view]
  congr 1;omega

theorem exit (x : Row) (u : Nat) (a : Int) :
    run x (gate+u) a=run (output x) u (16842+a) := by
  rw [outputAt,Fir.view_run,←run_add,view,show (-16842:Int)+(16842+a)=a by omega]

theorem swingAt (x : Row) (u : Nat) :
    view (swing x (gate+u)) (-16842)=change (output x) 68 (-3) u := by
  rw [swing,show 24520=gate+68 by decide,Alder.resume,Willow.view_change,outputAt]
  rfl

theorem launch (g : Literal.Stage x i m y) :
    Launched (output x) 16999 i (Control.Dense.load cmds (Willow.static (returnTo m) y)) :=
  g.fly.launch

theorem returned (g : Literal.Stage x 3 m y) : Held (swing x period) y (encode (m 2)) := by
  have r := restored (launch g)
  have p := Five.run_all cmds.safe r.1 r.2 (recognized 2)
  rw [show cmds.length=2 by decide] at p
  have q := Willow.route (f:=returnTo m) (y:=y) p
  rw [returnTo,labels.invert] at q
  have h : Recurrent.frame (Recurrent.frame (terminal (output x)) 2) 10=swing x period := by
    funext k
    have e (v : Row) : Recurrent.frame v 2=view (run v 26) (-12) := by
      funext a
      rw [Recurrent.frame,view]
      congr 1;omega
    rw [Twig.ten,e,terminalAt,←swingAt,swing]
    simp only [Fir.view_run,←run_add]
    rw [←Pine.afterEdit _ _ _ (by unfold gate;omega)]
    simp only [view,period,gate]
    congr 1 <;> omega
  rwa [h] at q

end Rule30.HiddenTile.Ivy.Rim
