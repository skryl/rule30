import Rule30.DoubleTapePentWatchEdit

/-! Hit exclusion for any replacement command. An early putative
hit would be a second burst separated by at least 533 ticks. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Watch
open Ruler Routing.Op Two.Feedback.Control
set_option Elab.async false


open Two.Feedback
variable {x y : Row} {q r : State} {p : Loop} {b : Bool} {t : Nat}

theorem Input.quiet (h : Input x y q b) (a : Site (run x 6033) p r)
    (l : t<6033) : ¬alarm.fires (run x t) := by
  intro f
  have s := fires.mp f
  by_cases small : t+533≤4166
  · have u := Watch.burst h.aperture
    obtain ⟨w,v,e⟩ := s.burst
    have tag : ∀ k≥(-4986:Int),Quad.shield 464 (Five.Guarded.after x 585 1049) k=
        shift (run x 585) (-464) k := by
      intro k lo
      rw [Quad.shield,if_neg (by unfold Quad.cells;omega),Five.Guarded.after,shift,shift,frame]
      congr 1
      omega
    have eq : ∀ j≥(-820:Int),
        run (Quad.shield 464 (Five.Guarded.after x 585 1049)) (t+533) j=w j := by
      intro j lo
      have d := Ruler.same tag (t+533) (j-↑(t+533:Nat)) (by omega)
      rw [move,shift,frame,frame,Int.sub_add_cancel,
        show j-↑(t+533:Nat)+ -464+↑(t+533:Nat)=j-464 by omega,
        ←run_add,show 585+(t+533)=t+1118 by omega,run_add x t] at d
      exact d.trans (e _ (by omega))
    have k := u.gap v eq
    omega
  have v : Site (run (run x t) (6033-t)) p r := by
    rw [←run_add,Nat.add_sub_of_le (by omega)]
    exact a
  have k := s.gap v (by omega)
  omega

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Watch
