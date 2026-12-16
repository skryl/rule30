import Rule30.WatchHeadCanalSoloLimitFourPatch

/-! Four checks on one autonomously evolving row, including an
intervention test on the generated low immediately before the last. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.LimitFour
open Quick.Seven.Library
open Steer (Present)
open Packet (Has)
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 250000
open Armed (A B C D F Prefix Live Launch Following Alarm Quiet Check closed beatAt)
open Plan.Packed (join pack pack_bit pack_lt ones)
open Packet (evolve)

variable {x : Row} {j : Int} {a b c d : Bool}

theorem finalLaunch (h : Prefix x j 69 (patch false false false false)) :
    Retry.Ready (run x 66) (j+6) true := by
  rw [show (66:Nat)=55+11 by decide,run_add,show j+6=j+5+1 by omega]
  exact Retry.fire (full h).2.2

theorem finalLock (h : Prefix x j 69 (patch false false false true)) :
    Present (run x 66) (j+6) true := by
  rw [show (66:Nat)=55+11 by decide,run_add,show j+6=j+5+1 by omega]
  exact Retry.stop (full h).2.2

theorem silent (h : Prefix x j 69 (patch false false false true)) (l : 66≤j) :
    Quiet x j := by
  intro t
  by_cases q : t<66
  · exact h.shield t 0 (by omega)
  have u := Gate.quiet _ _ (by omega : 11≤j+6) (finalLock h) (t-66)
  rw [←run_add,show 66+(t-66)=t by omega] at u
  rw [u]
  unfold beatAt Steer.wall Steer.base;congr 2;omega

theorem sharp (h : Prefix x j 69 (patch false false false d)) :
    Three x j ∧ run x 55 (j+43)=d ∧
      (d=false → Retry.Ready (run x 66) (j+6) true) ∧
      (d=true → Present (run x 66) (j+6) true) := by
  obtain ⟨p,q,r⟩ := full h
  refine ⟨⟨(opening h).packet,p.packet,q.packet⟩,?_,?_,?_⟩
  case refine_2 => intro e;subst d;exact finalLaunch h
  case refine_3 => intro e;subst d;exact finalLock h
  have u := r.packet 38 (by decide)
  rw [show j+43=j+5+↑(38:Nat) by omega]
  exact u.symm.trans ((show ∀v,(Retry.fuse (!v)).testBit 38=v by decide +kernel) d)

theorem intervention (h : Prefix x j 69 (patch false false false d))
    (l : 137≤j) (b : Bool) :
    Alarm (Retry.edit (run x 55) (j+5) b) ↔ b=false := by
  have r := Retry.edited (full h).2.2 b
  cases b
  · exact iff_of_true (Retry.later ((Retry.fire r).report (by omega))) rfl
  refine iff_of_false (Armed.quiet (j:=j+5) ?_) (by decide)
  intro t
  by_cases e : t<11
  · exact r.shield t 0 (by omega)
  have z := Gate.quiet _ _ (by omega : 11≤j+5+1) (Retry.stop r) (t-11)
  rw [←run_add,show 11+(t-11)=t by omega] at z
  rw [z]
  unfold beatAt Steer.wall Steer.base;congr 2;omega

theorem alarm (h : Prefix x j 69 (patch a b c d)) (l : 137≤j) :
    Alarm x ↔ a=true ∨ b=true ∨ c=true ∨ d=false := by
  cases a
  · cases b
    · cases c
      · cases d
        · exact iff_of_true (Retry.later ((finalLaunch h).report (by omega))) (by decide)
        exact iff_of_false (Armed.quiet (silent h (by omega))) (by decide)
      exact iff_of_true (Retry.later ((third h).2.report (by omega))) (by simp)
    exact iff_of_true (Retry.later ((second h).report (by omega))) (by simp)
  exact iff_of_true ((opening h).report l) (by simp)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.LimitFour
