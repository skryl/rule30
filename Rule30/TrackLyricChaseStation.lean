import Rule30.TrackLyricChaseSnapshot
import Rule30.TrackLyricChaseNeedle
import Rule30.CompassQueueFlareDriftMeetBefore

/-! Both stationary tests agree with the original first report date. The
spatial version reads one row. The temporal version starts eleven ticks
before its reporting date. Both continue working for late observers. -/
namespace Rule30.TrackLyric.Chase
open Rotor.Front.Pair.Compass
open Queue.Flare
open Queue.Flare.Drift
open Queue.Flare.Drift.Meet
open Mill (trace First)
open Mill.Socket (bare clock)
set_option Elab.async false
set_option maxHeartbeats 900000

variable {x : Row} {p t : Nat}

theorem clocked (s : Sent x p) (l : t<endTime p) :
    ∀j : Int,j≤2 → run x t j=run bare t j := by
  induction t with
  | zero =>
    intro j a
    exact s.unchanged (by unfold pos;omega)
  | succ t ih =>
    intro j a
    by_cases e : j=2
    · rw [e,Mill.Socket.orbit]
      exact s.arrives.1 _ l
    have h := ih (by omega)
    rw [run,run,Rule30.step,Rule30.step,h _ (by omega),h _ a,h _ (by omega)]

theorem dueWave (s : Sent x p) :
    Cut.PulseAt (run x (endTime p+9)) (-4) true := by
  have u := s.leaves.flight (45+66*p)
  rw [←run_add,show 33+26*(45+66*p)=endTime p+9 by unfold endTime;omega,
    show Mill.base (station p)-13*↑(45+66*p:Nat)= -4 by unfold Mill.base station;omega,
    decide_eq_true (by omega : (45+66*p)%2=1),Bool.false_xor] at u
  exact u

theorem still (t : Nat) : ¬monitor bare t := by
  have eq (j : Int) : run bare t j=run bare (t+11) j := by
    rw [Mill.Socket.orbit,Mill.Socket.orbit]
    exact same (by omega)
  exact fun u => u.elim (fun a => a (eq _)) (fun a => a (eq _))

theorem stillCard (t : Nat) : snapshot bare t=card t :=
  pattern fun j _ _ => Mill.Socket.orbit t j

theorem dark (t : Nat) : ¬flash bare t := by
  intro w
  apply w ⟨t%11,by omega⟩
  simp only [stillCard,card,Nat.mod_mod]

theorem early (s : Sent x p) (l : t<endTime p) : snapshot x t=card t := by
  apply pattern
  intro j _ u
  rw [clocked s l _ u,Mill.Socket.orbit]

theorem onsetMonitor (s : Sent x p) : First (monitor x) (endTime p-11) := by
  have l : 11≤endTime p := by unfold endTime;omega
  constructor
  · right
    rw [Nat.sub_add_cancel l,clocked s (by omega) _ (by decide),Mill.Socket.orbit,
      same (j:=40+39*↑(endTime p)) (by omega)]
    change clock (endTime p)≠trace x 2 (endTime p)
    rw [s.arrives.2.1,s.arrives.2.2.1]
    decide
  intro t b m
  apply still t
  unfold monitor at *
  rwa [clocked s (by omega) 1 (by decide),clocked s (by omega) 1 (by decide),
    clocked s (by omega) 2 (by decide),clocked s (by omega) 2 (by decide)] at m

/-- At the exact arrival date the first six cells retain their phase.
The final bit changes 0110101 to 0110100, written here left to right. -/
theorem firstWord (s : Sent x p) : snapshot x (endTime p)=22 := by
  have prior : ∀j : Int,j≤1 → run x (endTime p) j=run bare (endTime p) j := by
    intro j l
    have u := clocked s (t:=endTime p-1) (by unfold endTime;omega)
    rw [←Nat.sub_add_cancel (show 1≤endTime p by unfold endTime;omega),
      run,run,Rule30.step,Rule30.step,u _ (by omega),u _ (by omega),u _ (by omega)]
  unfold snapshot
  apply Cut.packedWord (z:=22)
  intro i l
  by_cases e : i=6
  · rw [e]
    exact s.arrives.2.1.symm
  rw [prior _ (by omega),Mill.Socket.orbit,same (j:=34+↑i+39*6) (by unfold endTime;omega)]
  exact (by decide +kernel : ∀k : Fin 6,
    (22:Nat).testBit k.val=bit (34+↑k.val+39*6)) ⟨i,by omega⟩

theorem onsetFlash (s : Sent x p) : First (flash x) (endTime p) := by
  constructor
  · unfold flash
    rw [firstWord s]
    decide +kernel
  intro t b f
  apply f ⟨t%11,by omega⟩
  simp only [early s b,card,Nat.mod_mod]

theorem constant (t : Nat) : ¬report bare t := by
  unfold report
  rw [Mill.Socket.orbit,expected]
  decide

theorem onsetNeedle (s : Sent x p) : First (report x) (endTime p) := by
  constructor
  · unfold report
    rw [show needle (endTime p)=2 by
      unfold needle endTime;rw [if_neg (by omega),if_neg (by omega)]]
    exact s.arrives.2.1
  intro t l u
  apply constant t
  have b : needle t≤2 := by unfold needle;split <;> (try split) <;> omega
  unfold report at *
  rwa [clocked s l _ b] at u

theorem bothStationary (s : Sent x p) (u : Nat) :
    let D := endTime p
    First (monitor x) (D-11) ∧ First (flash x) D ∧
    (∃t,D+u≤t ∧ t+11≤D+u+u/2+52 ∧ monitor x t) ∧
    (∃t,D+u≤t ∧ t≤D+u+u/2+52 ∧ flash x t) :=
  ⟨onsetMonitor s,onsetFlash s,recurs (dueWave s) u,flashes (dueWave s) u⟩

end Rule30.TrackLyric.Chase
