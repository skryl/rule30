import Rule30.WatchHeadCanalSoloChoicePin

/-! One natural source orbit, one common miss, and either a prompt
launch, a second miss followed by launch, or a permanent quiet lock. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Choice
open Quick.Seven.Library
open Steer (Present)
open Packet (Has)
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000
open Armed (A B C D F Prefix Live Launch Following Alarm Quiet Check closed beatAt)
open Plan.Packed (join pack pack_bit pack_lt ones)
open Packet (evolve)
open Wait (rawStep roll)
open Packet (agree)
open Edge (endWidth roll_first)
open Triple (validStep nextStep)
open Retry (Ready slot)

variable {x : Row} {j : Int} {b : Bool}

theorem generated (h : Prefix x j 72 (input b)) :
    x (j+71)=b ∧ Retry.Ready (run x 55) (j+5) false ∧
    run x 55 (j+43)=b ∧ run x 55 (j+48)=(b || !postpone (extra x j)) := by
  obtain ⟨m,a,_,z⟩ := loaded h
  obtain ⟨p,u,v⟩ := Mode.pins a
  rw [show j+43=j+5+38 by omega,show j+48=j+5+43 by omega]
  exact ⟨sent h,p,u,v.trans z⟩

theorem lock (h : Prefix x j 72 (input true)) : Present (run x 77) (j+7) true := by
  obtain ⟨m,a,_,_⟩ := loaded h
  rw [show (77:Nat)=55+22 by decide,run_add,show j+7=j+5+2 by omega]
  exact Mode.locked a

theorem decision (h : Prefix x j 72 (input false)) :
    Retry.Ready (run x 77) (j+7) (run x 55 (j+48)) ∧
    (run x 55 (j+48)=false → Retry.Ready (run x 99) (j+9) true) := by
  obtain ⟨m,a,_,_⟩ := loaded h
  rw [show j+48=j+5+43 by omega,(Mode.pins a).2.2,
    show (77:Nat)=55+22 by decide,show (99:Nat)=55+44 by decide,run_add,run_add,
    show j+7=j+5+2 by omega,show j+9=j+5+4 by omega]
  exact ⟨Mode.second a,Mode.third a⟩

theorem quick (h : Prefix x j 72 (input false)) (d : postpone (extra x j)=false) :
    Retry.Ready (run x 77) (j+7) true := by
  have v := (decision h).1
  rw [(generated h).2.2.2,d] at v
  exact v

theorem retry (h : Prefix x j 72 (input false)) (d : postpone (extra x j)=true) :
    Retry.Ready (run x 77) (j+7) false ∧ Retry.Ready (run x 99) (j+9) true := by
  have v := decision h
  rw [(generated h).2.2.2,d] at v
  exact ⟨v.1,v.2 rfl⟩

theorem silent (h : Prefix x j 72 (input true)) (l : 137≤j) : Quiet x j := by
  intro t
  by_cases c : t<77
  · exact h.shield t 0 (by omega)
  have f := Gate.quiet _ _ (by omega : 11≤j+7) (lock h) (t-77)
  rw [←run_add,show 77+(t-77)=t by omega] at f
  rw [f];unfold beatAt Steer.wall Steer.base;congr 2;omega

theorem station (h : Prefix x j 72 (input b)) (l : 137≤j) : Alarm x ↔ b=false := by
  cases b
  · obtain ⟨m,a,_,_⟩ := loaded h
    exact ⟨fun _ => rfl,fun _ => Retry.later (Mode.fired a (by omega))⟩
  exact ⟨fun g => False.elim (Armed.quiet (silent h l) g),fun g => Bool.noConfusion g⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Choice
