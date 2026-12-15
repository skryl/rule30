import Rule30.CompassQueueFlareDispatchTransit

/-! A unique transmission at the real completion of the first
reserved write. All ordinary source deliveries prior to that write,
and the entire productive alternative orbit, have no transmission.
The observer reads only site two. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Dispatch
open Pulse (Word)
open Column.Heartbeat (pulse breaks lost incompatible)

def output (s : CTS.Config program) : Word :=
  if s.tape.head?=some true then program.rules s.phase else []
def firstReserved (u : Word) (b : Bool) (i : Nat) :=
  output (stateAt u b i)=alarm ∧ ∀ j<i,output (stateAt u b j)≠alarm
def delivered (u : Word) (b : Bool) (t : Nat) :=
  ∃ i,firstReserved u b i ∧ t=tick u b (i+1)
def endTime (u : Word) := due u+delay (due u)

theorem reserved (s : CTS.Config program) : output s=alarm ↔ target.marked s := by
  obtain ⟨⟨i,h⟩,w⟩ := s
  change i<2 at h
  rcases show i=0 ∨ i=1 by omega with rfl|rfl <;>
    cases w with
    | nil => simp [output,Plan.Target.marked,alarm]
    | cons b w => cases b <;> simp [output,Plan.Target.marked,target,program,normal,alarm]

variable (u : Word) (b : Bool)

theorem firstWrite (i : Nat) : firstReserved u b i ↔ b=true ∧ i=writer u := by
  unfold firstReserved
  simp only [Ne,reserved]
  constructor
  · rintro ⟨h,g⟩
    cases b
    · exact False.elim ((perpetualSource u i).2 h)
    refine ⟨rfl,?_⟩
    rcases Nat.lt_trichotomy i (writer u) with l|l|l
    · exact False.elim ((earlier u true _ l).2 h)
    · exact l
    exact False.elim (g _ l (marked u))
  rintro ⟨rfl,rfl⟩
  exact ⟨marked u,fun i l => (earlier u true i l).2⟩

theorem date (t : Nat) : delivered u b t ↔ b=true ∧ t=due u := by
  constructor
  · rintro ⟨i,g,rfl⟩
    obtain ⟨rfl,rfl⟩ := (firstWrite u b i).mp g
    exact ⟨rfl,actualTime u⟩
  rintro ⟨rfl,rfl⟩
  exact ⟨writer u,(firstWrite u _ _).mpr ⟨rfl,rfl⟩,(actualTime u).symm⟩

theorem preparedAt :
    Key.Open (run (row u b) (due u)) (Focus.station (due u)) true := by
  rw [←time]
  exact arrival _ _ _ _ _ _ (enough u)

theorem transmission (t : Nat) :
    send (run (row u b) t) ↔ delivered u b t := by
  rw [date,row,sent _ _ _ _ _ _ (enough u),time]
  change t=due u ∧ run (row u b) (due u) (siteAt u)=true ↔ _
  rw [both,and_comm]

theorem onTime (i : Nat) (g : b=true → i<stepNo u) :
    send (run (row u b) (tick u b (i+1))) ↔ output (stateAt u b i)=alarm := by
  rw [transmission,date,reserved]
  cases b
  · exact iff_of_false (by simp) (perpetualSource u i).2
  have h := g rfl
  rcases Nat.lt_or_eq_of_le (show i≤writer u by unfold stepNo at h;omega) with l|rfl
  · have z := Binary.earlier (raw u true) (literal u true).2.2 (reached u) (i:=i+1)
      (by unfold stepNo;omega)
    have p : tick u true (i+1)<due u := by
      rw [←actualTime,tick,tick]
      omega
    exact iff_of_false (fun w => (Nat.ne_of_lt p) w.2) (earlier u true i l).2
  exact iff_of_true ⟨rfl,actualTime u⟩ (marked u)

theorem receiving :
    breaks (row u true) (endTime u) ∧
      ∀ t<endTime u,run (row u true) t 2=pulse t := by
  rw [endTime,←time]
  exact stop _ _ _ _ _ (enough u)

theorem running :
    Column.Heartbeat.intact (row u false) ∧
    (∀ t,run (row u false) t 2=pulse t) ∧
    ∀ p,0<p → (∀ t,run (row u false) (t+p) 2=run (row u false) t 2) → 11≤p := by
  rw [row,gap]
  exact perpetual _ _ _ _ _ (enough u)

theorem firstBreak (t : Nat) :
    breaks (row u b) t ↔ ∃ d, delivered u b d ∧ t=d+delay d := by
  simp only [date]
  constructor
  · intro h
    cases b
    · have g := (running u).1 (t-11)
      rw [Nat.sub_add_cancel h.1.1] at g
      exact False.elim (incompatible h.1 g)
    refine ⟨due u,⟨rfl,rfl⟩,?_⟩
    have g := (receiving u).1
    rcases Nat.lt_trichotomy t (endTime u) with l|l|l
    · exact False.elim (incompatible h.1 (g.2 _ h.1.1 l))
    · exact l
    exact False.elim (incompatible g.1 (h.2 _ g.1.1 l))
  rintro ⟨d,⟨rfl,rfl⟩,rfl⟩
  exact (receiving u).1

theorem detector : (∃ t,lost (row u b) t) ↔
    Halts CTS.next target.marked (CTS.initial program (tape u b)) := by
  rw [decision]
  cases b
  ·
    refine iff_of_false ?_ (by decide)
    rintro ⟨t,g⟩
    have a := (running u).1 (t-11)
    rw [Nat.sub_add_cancel g.1] at a
    exact incompatible g a
  exact iff_of_true ⟨_,(receiving u).1.1⟩ rfl

theorem observer : (∃ t,lost (row u b) t) ↔
    ∃ i,Binary.Report (watch u b) [2,3] 1 i 0 := by
  rw [detector,decision,confirmation]

theorem rescue :
    Column.Heartbeat.intact (clipped u) ∧
      ∀ t,run (clipped u) t 2=pulse (due u+t) := by
  rw [clipped,row,←time]
  exact veto _ _ _ _ _ (enough u)

theorem forceOther :
    breaks (Copy.flip (run (row u false) (due u)) (siteAt u)) (delay (due u)) := by
  rw [row,gap,←time]
  exact force _ _ _ _ _ (enough u)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Dispatch
