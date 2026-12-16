import Rule30.TagRelayApexBridge

/-! The moving Four store stays clear of a stationary sensor throughout any script and the last 443 ticks. -/
namespace Rule30.TagRelay.Apex
open HiddenTile.Holly.Home.Sixteen (Nibble Ready)

open HiddenTile
open Fir (view)
open HiddenTile.Holly.Home.Four (Store)
open Sixteen.Switch (Program Op)
variable {x v y : Row} {i a : Nibble} {t n k : Nat} {j : Int}

namespace Bridge

theorem spinSide (g : Store x (Holly.Home.Four.carry k y) i) (h : Store v (Holly.Home.Four.carry k y) a)
    (l : t≤13*k) (u : j+6*↑k+13<0) : run x t j=run v t j := by
  induction k generalizing x v i a t j with
  | zero =>
    rw [show t=0 by omega,run,run,g.base _ (by omega),h.base _ (by omega)]
  | succ k ih =>
    by_cases b : t≤13
    · apply light_cone
      intro r _ s
      rw [g.base _ (by omega),h.base _ (by omega)]
    have c : Holly.Home.Four.carry (k+1) y=Holly.batch Holly.Home.Four.advance (Holly.Home.Four.carry k y) := by
      rw [Holly.Home.Four.carry,List.replicate_succ];rfl
    rw [c] at g h
    have w := ih (Holly.Home.Four.pass g) (Holly.Home.Four.pass h)
      (t:=t-13) (j:=j+6) (by omega) (by omega)
    have e (z : Row) : Recurrent.frame z 1=view (run z 13) (-6) := by
      funext r
      rw [Recurrent.frame,view]
      congr 1;omega
    rw [e,e,Fir.view_run,Fir.view_run,view,view,←run_add,←run_add,
      show 13+(t-13)=t by omega,show (-6:Int)+(j+6)=j by omega] at w
    exact w

theorem opSide (o : Op) (g : Store x (o.issue y) i) (h : Store v (o.issue y) a)
    (l : t≤o.ticks) (u : j+↑o.distance+514<0) : run x t j=run v t j := by
  by_cases c : t≤514
  · apply light_cone
    intro r _ s
    rw [g.base _ (by omega),h.base _ (by omega)]
  cases o with
  | spin k =>
    simp only [Op.distance] at u
    exact spinSide (y:=y) (k:=k) g h l (by omega)
  | key _ => change t≤409 at l;omega
  | wide b =>
    cases b <;> simp [Op.ticks,Sixteen.Switch.Wide.ticks] at l <;> omega

open Sixteen.Switch (ticks)

/-- Each instruction starts with the same western continuation on both
orbits. The margin covers the longest single instruction and the final Lift. -/
theorem moving (p : Program) (g : Store x (Sixteen.Switch.issue p y) i) (h : Store v (Sixteen.Switch.issue p y) a)
    (l : t≤ticks p+443) (u : j+↑(Sixteen.Switch.distance p)+514<0) :
    run x t j=run v t j := by
  induction p generalizing x v i a t j with
  | nil =>
    change t≤0+443 at l
    apply light_cone
    intro r _ s
    rw [g.base _ (by omega),h.base _ (by omega)]
  | cons o p ih =>
    rw [ticks] at l
    rw [Sixteen.Switch.distance] at u
    by_cases c : t≤o.ticks
    · exact opSide o (y:=Sixteen.Switch.issue p y) g h c (by omega)
    rw [Sixteen.Switch.issue] at g h
    have z := ih (o.play g) (o.play h) (t:=t-o.ticks) (j:=j+↑o.distance)
      (by omega) (by omega)
    rw [Fir.view_run,Fir.view_run,view,view,←run_add,←run_add,
      show o.ticks+(t-o.ticks)=t by omega,
      show -↑o.distance+(j+↑o.distance)=j by omega] at z
    exact z

end Bridge


end Rule30.TagRelay.Apex
