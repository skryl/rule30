import Rule30.BobbinChorusAlarm

/-! One altered cell suffices at every tick along the ray. Any simultaneous changes farther west are immaterial. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Chorus
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Queue.Binary (age body)
open Queue.Tower.Sentry.Canal hiding First first
open Watched.Control.Motion.Vault.Ray (walk)
open Ruler (frame)
open Crossing (pin due point physical)
open Echo (actual carrier site tick)
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

variable {x y : Row} {w : Word} {i j k m n p r s t d : Nat}

theorem follows (h : Rightmost x (actual n s) (site n s d)) (u : Nat) :
    Rightmost (run x u) (actual n (s+u)) (site n (s+u) d) := by
  have f := h.after u
  rw [actual,←run_add,show site n s d+↑u=site n (s+u) d by
    rw [Echo.coordinates,Echo.coordinates];omega] at f
  exact f

theorem fromRay (h : Rightmost x (actual n s) (site n s d)) (g : 11≤d)
    (l : s≤mark n d) : reports (phase d) (run x) (mark n d-s) := by
  constructor
  · have e := follows h (mark n d-s)
    rw [Nat.add_sub_of_le l] at e
    exact exactHit g e
  exact fun t r => tooEarly _ (by omega) g (follows h t)

theorem first (n : Nat) (g : 11≤d) (l : s≤mark n d) :
    reports (phase d) (Echo.trial n d s) (mark n d) := by
  refine ⟨exactHit g (Echo.ray n d l),?_⟩
  intro t h
  by_cases f : t<s
  · rw [Echo.trial,QueueVeto.Frontier.Trace.edit,if_pos f]
    exact quiet _ _ _
  exact tooEarly _ h g (Echo.ray n d (by omega))

end Rule30.ForwardLoom.Bobbin.Fifo.Chorus
