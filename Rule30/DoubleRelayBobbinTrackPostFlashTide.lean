import Rule30.DoubleRelayBobbinTrackPostFlashPass
import Rule30.PentaMatchTideAlarm

/-! A shared fixed Tidepool receiver reports the generated sample
cofinally. This holds on every eastern input. The Match instance
continues to require its four source-only observations. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Flash.Tide
open Rotor.Front.Pair.Compass.Queue.Flare
open Pin.Passage (witness splice)
open Penta.Match.Tide (data Checks date measures)
set_option Elab.async false

variable {t u k : Nat} {a : Int}

private theorem cover (x : Row) (h : Tidepool.Opens t) :
    Pin.Port (run (Tidepool.install t x) t) (Pin.place t) := by
  rw [Tidepool.constructed _ h]
  exact Pin.cover ..

theorem ordinary (x : Row) (h : Tidepool.Opens t) :
    Service (signal (Tidepool.install t x)) (Tidepool.sample x t) (Pin.due t) := by
  have f := port (cover x h) (Pin.ready t)
  rw [Tidepool.constructed _ h,Pin.reads] at f
  rw [Tidepool.constructed _ h]
  exact f

theorem edited (x : Row) (h : Tidepool.Recovery t u k a) :
    Service (toggle (Tidepool.install t x) u (a+Pin.shift t 6))
      (Tidepool.edited x t u a) (Pin.due t) := by
  have l := h.early
  have e : run (witness (Tidepool.install t x) u (a+Pin.shift t 6)) t=
      run (Tidepool.patch x t u k a) (t-(u+k)) := by
    rw [Tidepool.patch,←splice,←run_add,←run_add,←Nat.add_assoc,Nat.add_sub_of_le l]
  have w := h.port x
  rw [←e] at w
  rw [coincide (cover x h.slot) w (Pin.ready t) (by omega)]
  have f := port w (Pin.ready t)
  rw [e,h.read] at f
  exact f

theorem dual (h : Checks 500491) (b : Bool) :
    run (Penta.Match.Tide.row 500491 b) 97120 16113098=b ∧
    Service (signal (Penta.Match.Tide.row 500491 b)) (!b) 32532440 ∧
    Service (toggle (Penta.Match.Tide.row 500491 b) 97120 16113098) b 32532440 := by
  have f := ordinary (data b) date.slot
  have e := edited (data b) date
  rw [h.natural,measures.2.2] at f
  rw [h.toggled,measures.2.2,show 97128+Pin.shift 500491 6=16113098 by decide +kernel] at e
  rw [←measures.2.1]
  exact ⟨Penta.Match.Tide.contact date.slot b,f,e⟩

theorem causal (h : Checks 500491) (b : Bool) (r s : Nat) :
    ((∃v,r≤v ∧ signal (Penta.Match.Tide.row 500491 b) v=true) ↔
      Halts CTS.next CTS.halted (Penta.Match.initial b)) ∧
    ((∃v,s≤v ∧ toggle (Penta.Match.Tide.row 500491 b) 97120 16113098 v=true) ↔
      ¬Halts CTS.next CTS.halted (Penta.Match.initial b)) := by
  rw [(dual h b).2.1.read r,(dual h b).2.2.read s,Penta.Match.halts]
  cases b <;> decide

end Rule30.DoubleRelay.Bobbin.Track.Post.Flash.Tide
