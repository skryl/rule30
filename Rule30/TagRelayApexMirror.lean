import Rule30.TagRelayApexShade

/-! Stationary phase-5 test through receipt, landing and every extra spin. The control and optional displacement can vary from one command to the next. -/
namespace Rule30.TagRelay.Apex
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Nibble Ready)
open Plan.Packed (join update ones)
open Rule30.Packet (Has evolve loss)
open Ruler (frame)
open Fir (view)
open Rotor.Front.Pair.Compass (stock bit)
open Sixteen.Ending (check)
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 240000000

open Holly.Home.Sixteen (build slide)

variable {x v y : Row} {i a : Nibble} {n t k z : Nat} {j : Int}

theorem signal (g : Ready x (route reader n y) i) (b : 148≤n) :
    run x 2115 sensor=decide (i=5) := by
  have e := (routed g b).hears (j:= -239) (t:=1453)
    (by change -1736-9*(n:Int)-2≤_;omega) (by decide)
  rw [start,Fir.view_run,view,←run_add] at e
  change run x 2115 sensor=_ at e
  rw [e]
  exact (by decide +kernel : ∀u : Nibble,
    (if (-239:Int)= -239 ∧ u=5 ∧ (1453:Nat)=1453 then true
      else stock (90+1453) (-239-↑(1453:Nat)))=decide (u=5)) i

theorem before_landing (g : Ready x (route reader n y) i) (h : Ready v (route reader n y) a)
    (b : 1291≤n) (l : t≤3782+10*n) (d : t≠2115) :
    run x t sensor=run v t sensor := by
  by_cases c : t<662
  · apply light_cone
    intro r _ u
    unfold sensor at u
    rw [g.base _ (by omega),h.base _ (by omega)]
  by_cases e : t≤3522+10*n
  · have w := (backing g (by omega)).same (backing h (by omega)) (t:=t-662) b
      (by change t-662≤1500+10*n+1360;omega) (by omega)
    rw [start,start,Fir.view_run,Fir.view_run,view,view,←run_add,←run_add,
        show 662+(t-662)=t by omega] at w
    exact w
  rw [show t=3522+10*n+(t-(3522+10*n)) by omega,run_add,run_add v]
  apply light_cone
  intro r _ u
  unfold sensor at u
  have f := (message_at g (by omega)).1 (r-(↑n-1182)) (by omega)
  have q := (message_at h (by omega)).1 (r-(↑n-1182)) (by omega)
  have w := f.trans q.symm
  rwa [view,view,show (n:Int)-1182+(r-(↑n-1182))=r by omega] at w

private theorem spun (g : Ready x (build k y) i) (h : Ready v (build k y) a)
    (p : t≤16*k) (s : j+7*↑k< -16) : run x t j=run v t j := by
  induction k generalizing x v i a j t with
  | zero =>
    rw [show t=0 by omega, run,run,g.base _ (by omega),h.base _ (by omega)]
  | succ k ih =>
    by_cases l : t≤16
    · apply light_cone
      intro r _ u
      rw [g.base _ (by omega),h.base _ (by omega)]
    rw [build] at g h
    have w := ih g.spin h.spin (t:=t-16) (j:=j+7) (by omega) (by omega)
    rw [slide,slide,Fir.view_run,Fir.view_run,view,view,←run_add,←run_add,
        show 16+(t-16)=t by omega,show (-7:Int)+(j+7)=j by omega] at w
    exact w

theorem Finish.compare (f : Finish)
    (g : Ready x (route reader (distance k+z) (f.west (carry k y))) i)
    (h : Ready v (route reader (distance k+z) (f.west (carry k y))) a)
    (l : t≤period k+10*z) (d : t≠2115) : run x t sensor=run v t sensor := by
  have b : 1291≤distance k+z := by unfold distance;omega
  let u := 3782+10*(distance k+z)
  by_cases c : t≤u
  · exact before_landing g h b c d
  have w := spun (f.arrived g (by omega)) (f.arrived h (by omega))
    (t:=t-u) (j:=sensor-(↑(distance k+z:Nat)-1291))
    (by unfold u distance period at *;omega) (by unfold sensor distance;omega)
  rw [Fir.view_run,Fir.view_run,view,view,←run_add,←run_add,
      show 3782+10*(distance k+z)+(t-u)=t by unfold u at *;omega,
      show (↑(distance k+z:Nat):Int)-1291+(sensor-(↑(distance k+z:Nat)-1291))=sensor by omega] at w
  exact w

theorem Finish.other (f : Finish) (g : Ready x (f.issue k y) i) (h : Ready v (f.issue k y) a)
    (l : t≤period k) (d : t≠2115) : run x t sensor=run v t sensor :=
  f.compare (k:=k) (z:=0) (y:=y) g h (by omega) d

theorem Finish.trace (f : Finish) (g : Ready x (f.issue k y) i) (h : Ready v (f.issue k y) a)
    (l : t≤period k) :
    run x t sensor≠run v t sensor ↔ t=2115 ∧ (i=5 ↔ a≠5) := by
  by_cases e : t=2115
  · subst t
    rw [signal g (far k),signal h (far k)]
    by_cases p : i=5 <;> by_cases q : a=5 <;> simp [p,q]
  simp [e,f.other g h l e]


end Rule30.TagRelay.Apex
