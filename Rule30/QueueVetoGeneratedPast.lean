import Rule30.QueueVetoGeneratedDetector

/-! No unobserved setup interval. Until the selected ray reaches
the station, the station sees either the blank exterior or an
always-quiet reference. A second finite test bridges to launch. -/
namespace Rule30.QueueVeto.Generated
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)

variable (k : Nat) (b : Bool)

theorem waiting (u : Nat) (l : u+31<date k) : ¬hit (run (start k b) u) 0 := by
  by_cases j : u≤entry k
  · have h : ∀ t : Nat, ∀ i>roof k+↑t,run (start k b) t i=false := by
      intro t
      induction t with
      | zero => simpa [run] using support k b
      | succ t ih =>
        intro i hi
        rw [run,step,ih _ (by omega),ih _ (by omega),ih _ (by omega)]
        rfl
    exact fun e => Bool.false_ne_true ((h u 1 (by unfold roof;omega)).symm.trans e.2)
  have z (i : Int) (a : 0≤i) :
      run (start k b) u i=run anchor (u-entry k) i := by
    have p : u=entry k+(u-entry k) := by omega
    conv => lhs;rw [p,run_add]
    exact light_cone (fun m t _ => atEntry k b m (by rw [position,ray];omega))
  have c := calm 0 (u-entry k)
  rw [hit,z _ (by decide),z _ (by decide)]
  simpa [hit] using c

theorem launched (u : Nat) (i : Int) (l : -268≤i-↑u) :
    run (start k b) (date k+u) i=run (plate k b) u i := by
  rw [run_add]
  exact light_cone (fun j q _ => atRank k b j (by omega))

theorem downstream (u : Nat) (l : u<201) : ¬hit (run (start k b) (date k+u)) (-41) := by
  rw [hit,launched k b u _ (by omega),launched k b u _ (by omega)]
  cases b with
  | false => exact ((panel k false).send (polarity k false) 1).1.2 u l
  | true => exact ((panel k true).block (polarity k true)).1 1 u

theorem before (t : Nat) (l : t≤date k) : ¬Match (run (start k b) t) := by
  intro m
  by_cases a : t+31<date k
  · exact waiting k b t a m.now
  have s := m.later
  rw [←run_add,show t+129=date k+(t+129-date k) by omega] at s
  exact downstream k b _ (by omega) s

end Rule30.QueueVeto.Generated
