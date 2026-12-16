import Rule30.DoubleRelayBobbinTrackSoloFenceCallSource

/-! The same stationary protocol for every CM2 instance. A listener can join
on any ordinary tick. Nonhalting jobs continue to make negative visits. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Call
open Rotor.Front.Pair.Compass
open ForwardLoom.Spur (heads)
open Post
set_option Elab.async false
set_option maxHeartbeats 2000000

open Reader
open Reader.Jobs (service accepts)
variable (a : Jobs.Job)

def board := row (Pulse.unit a 0)

/-- Exact arrival, including all boundaries between visits. -/
theorem timing (t : Nat) :
    alarm (board a) t ↔ ∃ n, t+3=visit (Pulse.unit a 0) n :=
  exact _ (Nat.zero_le _)

theorem responsive (cut : Nat) : ∃ t≥cut, alarm (board a) t :=
  again _ cut

theorem first (n : Nat) :
    let s := Pulse.unit a 0
    let arm := (stage s n).beginAt
    let send := visit s n
    (∀ t, arm≤t → t+3<send → ¬alarm (board a) t) ∧
      alarm (board a) (send-3) := by
  let s := Pulse.unit a 0
  have g := growth s n
  refine ⟨fun t l r h => ?_,(timing a _).mpr ⟨n,by change visit s n-3+3=visit s n;omega⟩⟩
  exact (Nat.ne_of_lt r)
    (((window s n).classified l (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) r)
      (window s (n+1)).start).mp h)

theorem fixed (cut : Nat) :
    (∃ t≥cut, alarm (board a) t ∧ run (board a) (t+3) 16=false) ↔
      Two.CM.Terminates a.1 a.2 := by
  let s := Pulse.unit a 0
  constructor
  · rintro ⟨t,_,h⟩
    obtain ⟨n,_,g⟩ := (live s (t:=t) (Nat.zero_le _)).mp h
    exact (Jobs.reports a).mp ⟨(stage s n).index,g⟩
  intro h
  obtain ⟨k,e⟩ := Jobs.permanent a h
  let n := cut+k
  have u := (bounds s n).1
  have b := growth s n
  have f : n≤(stage s n).beginAt := Nat.le_trans (Nat.le_add_left _ _) (later s n)
  have g : k≤(stage s n).index := by unfold n at *;omega
  have d : cut+3≤visit s n := by unfold n at *;omega
  refine ⟨visit s n-3,by omega,?_⟩
  exact (live s (Nat.zero_le _)).mpr ⟨n,by omega,e _ g⟩

/-- The raw pin eventually settles on each branch, when sampled at the
locally announced visits. This does not assert a constant column. -/
theorem eventual (h : Two.CM.Terminates a.1 a.2) :
    ∃ k, ∀ n≥k, run (board a) (visit (Pulse.unit a 0) n) 16=false := by
  obtain ⟨k,e⟩ := Jobs.permanent a h
  refine ⟨k,fun n l => ?_⟩
  let s := Pulse.unit a 0
  have g : heads s.source s.payload (rank s n)=true :=
    e _ (Nat.le_trans l (bounds s n).1)
  exact (next s n).trans (by rw [g];rfl)

theorem negative (h : ¬Two.CM.Terminates a.1 a.2) (t : Nat) (l : alarm (board a) t) :
    run (board a) (t+3) 16=true := by
  cases e : run (board a) (t+3) 16
  · exact False.elim (h ((fixed a t).mp ⟨t,Nat.le_refl _,l,e⟩))
  rfl

end Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Call
