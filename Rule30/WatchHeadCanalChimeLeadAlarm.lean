import Rule30.WatchHeadCanalChimeLeadWindow

/-! The fixed oscillator has no access to the Queue parser, the
extra six-bit field convention or the position of the writer.
Its one accepting request breaks the next return of site zero. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Chime.Lead
open Watched.Control.Seven.Edge
open Sound

variable (xs : List Letter)

def alarmDate := stage xs+stamp (depth (stage xs))+1
def attempts := 217+10*stage xs

theorem date : alarmDate xs=Port.test (attempts xs)+8 := by
  unfold alarmDate attempts Port.test stamp depth
  omega

theorem armed (a : Bool) : Port.Armed (physical xs a) := by
  refine ⟨west _ _,fun i l => before _ _ _ ?_⟩
  change i≤stage xs;unfold stage;omega

theorem first :
    Watched.Control.First (physical xs true) (stage xs+stamp (depth (stage xs))) := by
  have u := Chime.first (depth (stage xs))
  constructor
  · rw [run_add,arrived]
    exact u.1
  intro i l
  by_cases h : i≤stage xs
  · exact before _ _ _ h
  rw [show i=stage xs+(i-stage xs) by omega,run_add,arrived]
  exact u.2 _ (by omega)

theorem broken : Break (physical xs true) (alarmDate xs) :=
  Sound.failure (armed xs true).1 (first xs)
    (by unfold stamp depth;omega) (by unfold stamp;omega)

theorem ringing : Rings (physical xs false) := by
  apply Sound.quiet (armed xs false).1
  rintro ⟨i,h⟩
  by_cases l : i≤stage xs
  · exact before _ _ _ l h
  rw [show i=stage xs+(i-stage xs) by omega,run_add,arrived] at h
  exact absent (negative _) ⟨_,h⟩

theorem quiet (a : Bool) (j : Nat) (h : a=true → j<attempts xs) :
    Port.sample (physical xs a) j=true := by
  cases a
  · exact (Port.characterize (armed xs false)).2.2.mp (ringing xs) j
  have u := broken xs
  rw [date] at u
  exact (Port.necessary (armed xs true) u).1 j (h rfl)

theorem trigger :
    Port.Clear (physical xs true) (attempts xs) ∧
    Port.sample (physical xs true) (attempts xs)=false := by
  have u := broken xs
  rw [date] at u
  exact Port.necessary (armed xs true) u

theorem alive (a : Bool) (j : Nat) (h : a=true → j<attempts xs) :
    let z := run (physical xs a) (Port.test j)
    Port.Front z ∧ z 4=true ∧
    (∀b,alarmBit.fires (run (trial z 4 b) 8) ↔ b=false) := by
  have q : Port.Clear (physical xs a) (j+1) := fun i l => quiet xs a i (fun r => by
    have := h r;omega)
  have u := Port.live (armed xs a) q
  exact ⟨u.1,u.2.1,u.2.2.1⟩

theorem reports (a : Bool) :
    (Failed (physical xs a) ↔ marked xs a) ∧
    (alarmBit.eventually (physical xs a) ↔ marked xs a) := by
  rw [tagEvent]
  cases a
  · exact ⟨iff_of_false (ringing xs).safe.2 (by decide),
      iff_of_false (ringing xs).safe.1 (by decide)⟩
  exact ⟨iff_of_true (broken xs).failed rfl,iff_of_true ⟨_,(broken xs).first.1⟩ rfl⟩

theorem distinct (ys : List Letter) (h : alarmDate xs=alarmDate ys) : xs=ys := by
  unfold alarmDate stamp depth stage completed at h
  have free : completed xs=completed ys := by unfold completed;omega
  have g (z : List Letter) :
      2^(count z)≤rank z+1 ∧ rank z+3≤3*2^(count z) := by
    suffices u : ∀w : Compass.Pulse.Word,2^w.length≤span w+1 ∧ span w+3≤3*2^w.length from u _
    intro w;induction w with
    | nil => decide
    | cons b w ih =>
      rw [span,List.length_cons,Nat.pow_succ]
      cases b <;> simp <;> omega
  have p := g xs
  have q := g ys
  have eq : count xs=count ys := by
    have z (a b : Nat) (l : a<b) : 2^a*2≤2^b := by
      rw [←Nat.pow_succ]
      exact Nat.pow_le_pow_right (by decide) l
    rcases Nat.lt_trichotomy (count xs) (count ys) with l|l|l
    · have := z _ _ l;omega
    · exact l
    have := z _ _ l;omega
  rw [completed,completed,eq] at free
  exact recover xs ys (Nat.add_right_cancel free)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Chime.Lead
