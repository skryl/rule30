import Rule30.WatchHeadCanalSoloChoicePrepare

/-! On a low the second chance is either accepted immediately or
missed once more. A high leaves the gate permanently insensitive. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Choice
open Quick.Seven.Library
open Steer (Present)
open Packet (Has)
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
open Armed (A B C D F Prefix Live Launch Following Alarm Quiet Check closed beatAt)
open Plan.Packed (join pack pack_bit pack_lt ones)
open Packet (evolve)
open Wait (rawStep roll)
open Packet (agree)
open Edge (endWidth roll_first)
open Triple (validStep nextStep)
open Retry (Ready slot)

namespace Mode
variable {m : Mode} {p : Bool} {x : Row} {j : Int}

def course : Mode → Bool → List Nat
  | Mode.control,false => [43,38]
  | Mode.control,true => [42,36]
  | quick,false => [39,35]
  | quick,true => [37,33]
  | direct,false => [45,42]
  | direct,true => [42,33]
  | Mode.late,false => [52,48]
  | Mode.late,true => [52,48]

theorem locked (h : m.staged true x j) : Present (run x 22) (j+2) true := by
  have u := walk h (show path m.width (m.pin true) (m.course true) 32 closed=true
    by cases m <;> decide +kernel)
  rw [show (m.course true).length=2 by cases m <;> rfl] at u
  exact ⟨u.west,u.packet⟩

theorem second (h : m.staged false x j) : Retry.Ready (run x 22) (j+2) m.prompt := by
  have u := walk h (show path m.width (m.pin false) (m.course false)
    35 (Retry.slot m.prompt)=true by cases m <;> decide +kernel)
  rw [show (m.course false).length=2 by cases m <;> rfl] at u
  exact u

theorem third (h : m.staged false x j) (a : m.prompt=false) :
    Retry.Ready (run x 44) (j+4) true := by
  have e : m=Mode.late := by cases m <;> simp_all only [prompt,Bool.true_eq_false]
  subst m
  exact walk h (show path Mode.late.width (Mode.late.pin false)
    [52,48,43,38] 35 (Retry.slot true)=true by decide +kernel)

theorem silent (h : m.staged true x j) (l : 137≤j) : Quiet x j := by
  intro t
  by_cases c : t<22
  · exact h.shield t 0 (by omega)
  have f := Gate.quiet _ _ (by omega : 11≤j+2) (locked h) (t-22)
  rw [←run_add,show 22+(t-22)=t by omega] at f
  rw [f];unfold beatAt Steer.wall Steer.base;congr 2;omega

theorem fired (h : m.staged false x j) (l : 137≤j) : Alarm x := by
  cases u : m.prompt
  · exact Retry.later ((third h u).report (by omega))
  have v := second h
  rw [u] at v
  exact Retry.later (v.report (by omega))

theorem signal (h : m.staged p x j) (l : 137≤j) : Alarm x ↔ p=false := by
  cases p
  · exact ⟨fun _ => rfl,fun _ => fired h l⟩
  exact ⟨fun g => False.elim (Armed.quiet (silent h l) g),fun g => Bool.noConfusion g⟩

end Mode
end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Choice
