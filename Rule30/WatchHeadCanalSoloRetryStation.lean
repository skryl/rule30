import Rule30.WatchHeadCanalSoloRetryWire

/-! The same three-site local trigger can be offered again at ticks
22 and 44. If the final contact is absent the clock runs forever. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Retry
open Quick.Seven.Library
open Steer (Present)
open Packet (Has)
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
open Armed (A B C D F Prefix Live Launch Following Alarm Quiet Check closed beatAt)

variable {x : Row} {j : Int} {idle a b v : Bool}

theorem later {t : Nat} (h : Alarm (run x t)) : Alarm x := by
  obtain ⟨u,e⟩ := h
  refine ⟨t+u,?_⟩
  rw [←run_add,←run_add,←Nat.add_assoc] at e
  exact e

theorem fire (h : Prefix x j 40 (fuse true)) : Ready (run x 11) (j+1) true :=
  h.forced (by decide +kernel)

theorem stop (h : Prefix x j 40 (fuse false)) : Present (run x 11) (j+1) true := by
  have e := h.forced (show Check 40 (fuse false) 32 [closed] by decide +kernel)
  exact ⟨e.west,e.packet⟩

theorem third (h : Prefix x j 59 (program idle false false v)) :
    (v ≠ idle → Ready (run x 44) (j+4) true) ∧
    (v=idle → Present (run x 44) (j+4) true) := by
  have z := terminal h
  rw [show (44:Nat)=33+11 by decide,run_add,show j+4=j+3+1 by omega]
  constructor
  · intro p
    rw [show (v != idle)=true by simpa] at z
    exact fire z
  intro p
  rw [p,bne_self_eq_false] at z
  exact stop z

theorem quiet (h : Prefix x j 59 (program idle false false idle)) (l : 44≤j) :
    Quiet x j := by
  intro t
  by_cases c : t<44
  · exact h.shield t 0 (by omega)
  have e := Gate.quiet _ _ (by omega : 11≤j+4) ((third h).2 rfl) (t-44)
  rw [←run_add,show 44+(t-44)=t by omega] at e
  rw [e]
  unfold beatAt Steer.wall Steer.base;congr 2;omega

theorem station (h : Prefix x j 59 (program idle a b v)) (l : 137≤j) :
    Alarm x ↔ a=true ∨ b=true ∨ v ≠ idle := by
  constructor
  · intro e
    cases a
    · cases b
      · exact .inr (.inr (fun d => Armed.quiet (quiet (d ▸ h) (by omega)) e))
      exact .inr (.inl rfl)
    exact .inl rfl
  intro e
  cases a
  · cases b
    · have g : v ≠ idle := by simpa using e
      exact later (((third h).1 g).report (by omega))
    exact later ((second h).report (by omega))
  exact (ports h).1.report l

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Retry
