import Rule30.QueueVetoDecoyFlip

/-! The edited trajectories still use the original stationary
detector from initialization. One address-band flip at the
candidate command reverses the all-time verdict. -/
namespace Rule30.QueueVeto.Frontier.Uniform.Decoy
open Rotor.Front.Pair.Compass hiding bit
open Queue.Tower.Sentry.Canal hiding first
open Queue.Fast (Clock Top)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body parse State Move)
open Ruler (frame)
open Pulse (Word)
open Copper.Pad (program first second)
open CyclicScan
open Parity (bit odd total)
open Repetition

variable (w : Word) (b : Bool)

theorem matched (t : Nat) :
    trial w b (slot w b+t)=Frontier.trial fixed w b (base w b) t := by
  have e : signalSite w.length=aim fixed w b (base w b) := by
    rw [aim,show (fixed w b).tick=base w b+flight w.length from rfl,Nat.add_sub_cancel_left]
    rfl
  rw [trial,(routed w b).1,Trace.delayed,if_neg (by omega),Nat.add_sub_cancel_left,
    Uniform.matched,Frontier.trial,e]
  rfl

theorem reverse :
    Finish w.length (trial w b) (!bit w b) := by
  have a := reverses w b 0 (Nat.zero_le _)
  rw [Nat.add_zero] at a
  have f := (schedule w b).2.2.1
  have p (t : Nat) (l : t<slot w b) : ¬Watched.alarm.fires (trial w b t) := by
    rw [trial,Trace.edit,if_pos (by rw [(routed w b).1];omega)]
    exact prior w b _ (by rw [(schedule w b).2.1];omega)
  constructor
  · intro h
    have z := a.2 (by simpa using h)
    constructor
    · rw [f,matched]
      exact z.1
    intro t l
    by_cases m : t<slot w b
    · exact p t m
    rw [show t=slot w b+(t-slot w b) by omega,matched]
    exact z.2 _ (by omega)
  intro h t
  by_cases m : t<slot w b
  · exact p t m
  rw [show t=slot w b+(t-slot w b) by omega,matched]
  exact a.1 (by simpa using h) _

theorem outcome :
    let c := clock w b
    let n := w.length
    let i := command n
    let t := signalAt n
    let r := emptyAt n
    let x := boot w b
    let z := trial w b
    parse c 3 (c.row t) i falseTape=true ∧ parse c 3 (c.row r) (i+1) []=true ∧
    (t=instant w b i ↔ bit w b=false) ∧
    run x t (signalSite n)=bit w b ∧
    (bit w b=false → Watched.Control.First x (reportAt n) ∧
      ∀ j, ¬Watched.alarm.fires (z j)) ∧
    (bit w b=true → (∀ j, ¬Watched.alarm.fires (run x j)) ∧
      Watched.alarm.fires (z (reportAt n)) ∧
      ∀ j<reportAt n, ¬Watched.alarm.fires (z j)) := by
  exact ⟨(singleton ..).mpr ⟨rfl,rfl⟩,(empty ..).mpr ⟨rfl,rfl⟩,eq_comm.trans (trueSlot ..),
    signal ..,fun h => ⟨rings w b h,(reverse w b).2 (by simp [h])⟩,
    fun h => ⟨quiet w b h,(reverse w b).1 (by simp [h])⟩⟩

end Rule30.QueueVeto.Frontier.Uniform.Decoy
