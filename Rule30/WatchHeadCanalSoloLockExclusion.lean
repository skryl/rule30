import Rule30.WatchHeadCanalSoloLockTrace

/-! The high branch excludes all subsequent 137-plate ports,
including ports translated to a different position. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Lock
open Quick.Seven.Library
open Steer (Present)
open Packet (Has)
set_option Elab.async false
set_option maxRecDepth 5500

variable {x : Row} {j : Int}

theorem phases (h : Gate.Ready x j true) (t : Nat) :
    AtPhase (run x t) (if t<5 then whereAt 148 t (startup t)
      else whereAt 0 ((t-5)%11) (outgoing ((t-5)%11))) := by
  split
  · exact boot h (by assumption)
  have a : Present (run x 5) (j-33) true := h.launch
  have b : Present (run (run x 5) (11*((t-5)/11))) (j+ -33+↑((t-5)/11)) true := by
    have e := a.repeat ((t-5)/11)
    rw [Steer.move,if_pos rfl,Int.one_mul] at e
    exact e
  have z := passing b (t:=(t-5)%11) (by omega)
  rw [←run_add,←run_add,show 5+(11*((t-5)/11)+(t-5)%11)=t by omega] at z
  exact z

theorem excludes (h : Gate.Ready x j true) (t : Nat) :
    ¬AtPhase (run x t) 71 ∧ (0<t → ¬AtPhase (run x t) 126) := by
  have z := phases h t
  have w : ∀i : Fin 5,whereAt 148 i.val (startup i.val)≠71 ∧
      (0<i.val → whereAt 148 i.val (startup i.val)≠126) := by decide +kernel
  have f : ∀i : Fin 11,whereAt 0 i.val (outgoing i.val)≠71 ∧
      whereAt 0 i.val (outgoing i.val)≠126 := by decide +kernel
  split at z
  · have a := w ⟨t,by omega⟩
    exact ⟨fun e => a.1 (z.unique e),fun l e => a.2 l (z.unique e)⟩
  have a := f ⟨(t-5)%11,by omega⟩
  exact ⟨fun e => a.1 (z.unique e),fun _ e => a.2 (z.unique e)⟩

theorem noRetry (h : Gate.Ready x j true) {t : Nat} (l : 0<t) (i : Int) (b : Bool) :
    ¬Gate.Ready (run x t) i b := fun e => (excludes h t).2 l (gate e)

theorem noPacket (h : Gate.Ready x j true) (t : Nat) (i : Int) :
    ¬Welcome.Hit (run x t) i := fun e => (excludes h t).1 (received e)

theorem noWest (h : Gate.Ready x j true) (t : Nat) (i : Int) :
    ¬Present (run x t) i false := by
  intro g
  have e := Welcome.strip g
  rw [←run_add] at e
  exact noPacket h _ _ e

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Lock
