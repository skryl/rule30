import Rule30.PentaDifferenceClock

/-! A phase-free, one-site alarm. Seven ones then two zeroes at
site −7 cannot occur in its normal column. The first missed beat is
the last bit of this nine-tick word. -/
namespace Rule30.Penta.Slant.Difference
set_option Elab.async false

def burst (x : Row) (t : Nat) :=
  ∀ j : Fin 9, run x (t+j.val) (-7)=decide (j.val<7)
def rings (x : Row) := ∃ t, burst x t
def firstBurst (x : Row) (t : Nat) :=
  burst x t ∧ ∀ u,burst x u → t≤u

set_option maxRecDepth 3000 in
set_option maxHeartbeats 10000000 in
theorem forbidden : ∀ t : Fin 442, ¬∀ j : Fin 9,
    beat (t.val+j.val)=decide (j.val<7) := by decide +kernel

theorem absent {x : Row} {t : Nat} (h : ∀ u<t+9,run x u (-7)=beat u) : ¬burst x t := by
  intro b
  apply forbidden ⟨t%442,by omega⟩
  intro j
  rw [←b j,h _ (by omega),modBeat,modBeat (t+j.val)]
  rw [show (t%442+j.val)%442=(t+j.val)%442 by omega]

theorem expected : ∀ j : Fin 8,beat (332+j.val)=decide (j.val<7) := by decide +kernel

variable {s : Stream} {i : Nat}
def startTime (i : Nat) := arrival i-8

theorem First.burst (e : First s i) : burst (row s) (startTime i) := by
  intro j
  have d := schedule i
  have l : startTime i+8=arrival i := by unfold startTime arrival;omega
  by_cases z : j.val=8
  · rw [z,l,e.broken.1];rfl
  rw [e.same (by omega),modBeat,show (startTime i+j.val)%442=332+j.val by omega]
  exact expected ⟨j.val,by omega⟩

theorem First.earliest (e : First s i) : firstBurst (row s) (startTime i) := by
  refine ⟨e.burst,fun u h => Nat.le_of_not_lt (fun l => ?_)⟩
  unfold startTime at l
  exact absent (fun _ g => e.same (by omega)) h

theorem vertical (s : Stream) : rings (row s) ↔ ¬Quiet s := by
  constructor
  · rintro ⟨t,b⟩ h
    exact absent (fun u _ => (oscillator s).mpr h u) b
  intro h
  obtain ⟨i,a⟩ := (either s).resolve_left h
  exact ⟨_,a.burst⟩

theorem firstVertical (s : Stream) (t : Nat) :
    firstBurst (row s) t ↔ ∃ i,First s i ∧ t=startTime i := by
  constructor
  · intro e
    obtain ⟨i,a⟩ := (either s).resolve_left ((vertical s).mp ⟨t,e.1⟩)
    exact ⟨i,a,Nat.le_antisymm (e.2 _ a.burst) (a.earliest.2 _ e.1)⟩
  rintro ⟨i,a,rfl⟩
  exact a.earliest

end Rule30.Penta.Slant.Difference
