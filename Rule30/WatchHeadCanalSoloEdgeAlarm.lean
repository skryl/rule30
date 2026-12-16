import Rule30.WatchHeadCanalSoloEdgeDelay

/-! The regenerated bit completely decides the alarm. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Edge
open Quick.Seven.Library
open Steer (Present)
open Packet (Has)
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
open Armed (A B C D F Prefix Live Launch Following Alarm Quiet Check closed beatAt)
open Plan.Packed (join pack pack_bit pack_lt ones)
open Packet (evolve)
open Wait (rawStep roll socket bridge Waiting Miss Returns visit)
open Packet (agree)

variable {x : Row} {j : Int} {b : Bool}

theorem launch (h : Prefix x j 153 (gate true)) :
    Retry.Ready (run x 231) (j+21) true :=
  (follow h toSend).1.shorten (by decide) reached

theorem lock (h : Prefix x j 153 (gate false)) :
    Present (run x 209) (j+19) true := by
  have a := (follow h toLock).1.shorten (by decide) shut
  exact ⟨a.west,a.packet⟩

theorem silent (h : Prefix x j 153 (gate false)) (l : 137≤j) : Quiet x j := by
  intro t
  by_cases p : t<209
  · have a := (follow h toLock).2 (t/11) (by change t/11<19;omega)
    rw [show t=11*(t/11)+t%11 by omega,run_add,a.shield _ 0 (by omega)]
    unfold beatAt Steer.wall Steer.base;congr 2;omega
  have r := Gate.quiet _ _ (by omega : 11≤j+19) (lock h) (t-209)
  rw [←run_add,show 209+(t-209)=t by omega] at r
  rw [r];unfold beatAt Steer.wall Steer.base;congr 2;omega

theorem actual (h : Prefix x j 153 (gate b)) (l : 137≤j) : Alarm x ↔ b=true := by
  cases b
  · exact ⟨fun g => False.elim (Armed.quiet (silent h l) g),fun g => Bool.noConfusion g⟩
  exact ⟨fun _ => rfl,fun _ => Retry.later ((launch h).report (by omega))⟩

theorem before (h : Prefix x j 343 (source b)) (l : 137≤j) {t : Nat} (p : t<396) :
    run x t 0=beatAt j t 0 :=
  Wait.before l ((waiting h).1 (t/22) (by omega)).1 (d:=t%22) (by omega) |>
    fun q => by rwa [show 22*(t/22)+t%22=t by omega] at q

theorem unmarked (h : Prefix x j 343 (source true)) (l : 137≤j) : Quiet x j := by
  intro t
  by_cases p : t<396
  · exact before h l p
  have v := silent (route h).1 (by omega) (t-396)
  rw [←run_add,show 396+(t-396)=t by omega] at v
  rw [v];unfold beatAt Steer.wall Steer.base;congr 2;omega

theorem selected (h : Prefix x j 343 (source false)) :
    Retry.Ready (run x 627) (j+57) true := by
  have a := launch (route h).1
  rw [←run_add,show j+36+21=j+57 by omega] at a
  exact a

theorem station (h : Prefix x j 343 (source b)) (l : 137≤j) : Alarm x ↔ b=false := by
  cases b
  · exact ⟨fun _ => rfl,fun _ => Retry.later ((selected h).report (by omega))⟩
  exact ⟨fun g => False.elim (Armed.quiet (unmarked h l) g),fun g => Bool.noConfusion g⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Edge
