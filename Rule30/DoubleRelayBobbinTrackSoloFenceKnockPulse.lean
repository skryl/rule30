import Rule30.DoubleRelayBobbinTrackSoloFenceKnockSource

/-! A single stationary listener for all compiled jobs. The five-bit prefix
announces every trial and the next raw bit answers it. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Knock
open Rotor.Front.Pair.Compass
open ForwardLoom.Spur (heads)
open Post
set_option Elab.async false
set_option maxHeartbeats 2000000

open Reader
open Reader.Jobs (payload service)
open Fence.Pulse (unit)
variable (a : Jobs.Job)

def seed := row (unit a 0)

theorem literal (i : Int) (l : 11<i) :
    seed a i=east Penta.Pulse.source (payload a) 38 i :=
  header (unit a 0) i (by change (11:Int)-↑(0:Nat)<i;omega)

theorem visits (cut : Nat) : ∃t≥cut,bell (seed a) t := again (unit a 0) cut

theorem origin (t : Nat) : yes (seed a) t ↔ ∃n,t+5=visit (unit a 0) n ∧
    (HiddenTile.Ivy.Fifo.line Penta.Pulse.source (payload a)
      (Penta.Pulse.tick (stage (unit a 0) n).index)).head?=some true := by
  rw [seed,answer (unit a 0) (by exact Nat.zero_le _)]
  exact exists_congr (fun n => and_congr_right fun _ => Jobs.meaning a _)

theorem halt (cut : Nat) : (∃t≥cut,yes (seed a) t) ↔ Two.CM.Terminates a.1 a.2 := by
  let s := unit a 0
  constructor
  · rintro ⟨t,_,h⟩
    obtain ⟨n,_,g⟩ := (answer s (t:=t) (Nat.zero_le _)).mp h
    exact (Jobs.reports a).mp ⟨(stage s n).index,g⟩
  intro h
  obtain ⟨k,e⟩ := Jobs.permanent a h
  let n := cut+k
  have b := (bounds s n).1
  have f : n≤(stage s n).beginAt := Nat.le_trans (Nat.le_add_left _ _) (later s n)
  have g := reach s n
  have d : cut+5≤visit s n := by unfold n at *;omega
  have m : k≤(stage s n).index := by unfold n at *;omega
  refine ⟨visit s n-5,by omega,?_⟩
  exact (answer s (Nat.zero_le _)).mpr ⟨n,by omega,e _ m⟩

theorem steady (h : Two.CM.Terminates a.1 a.2) :
    ∃ k, ∀ n≥k, run (seed a) (visit (unit a 0) n) 11=false := by
  obtain ⟨k,e⟩ := Jobs.permanent a h
  refine ⟨k,fun n l => ?_⟩
  let s := unit a 0
  have g : heads s.source s.payload (rank s n)=true :=
    e _ (Nat.le_trans l (bounds s n).1)
  exact (data s n).trans (by rw [g];rfl)

theorem negative (h : ¬Two.CM.Terminates a.1 a.2) (t : Nat) (l : bell (seed a) t) :
    run (seed a) (t+5) 11=true := by
  cases e : run (seed a) (t+5) 11
  · exact False.elim (h ((halt a t).mp ⟨t,Nat.le_refl _,l,e⟩))
  rfl

end Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Knock
