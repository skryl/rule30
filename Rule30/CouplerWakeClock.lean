import Rule30.CouplerWake

/-! Each thirteen-tick cycle has two input positions in time.
The receiver observes the station every tick, without a timer. -/
namespace Rule30.Coupler
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet
open Repetition
namespace Wake

def Low (x : Row) (b : Int) (t : Nat) :=
  (t%13=4 ∨ t%13=10) ∧ run x t (b+4)=false

def Contact (x : Row) (b : Int) (t : Nat) :=
  Low x b t ∧ ∀ i<t, ¬Low x b i

def arrival (t : Nat) := t+(13-t%13)

variable {x : Row} {b : Int} {t : Nat}

theorem accepted_iff : enabled ((11+t)%13) (run x t (b+4))=true ↔ Low x b t := by
  simp only [enabled,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',beq_iff_eq,Low]
  rw [show ((11+t)%13=2) ↔ (t%13=4) by omega,
    show ((11+t)%13=8) ↔ (t%13=10) by omega]

theorem Ready.waiting (h : Ready x b) (s : ∀ i<t, ¬Low x b i) :
    Armed (run x t) b (11+t) := by
  induction t with
  | zero => exact h.arm
  | succ t ih =>
    have u := ih (fun i r => s i (by omega))
    rw [←Nat.add_assoc]
    apply u.next
    cases e : enabled ((11+t)%13) (run x t (b+4)) with
    | false => rfl
    | true => exact False.elim (s t (by omega) (accepted_iff.mp e))

theorem Ready.first (h : Ready x b) (c : Contact x b t) :
    First x b (arrival t) := by
  have z := (h.waiting c.2).trigger (accepted_iff.mpr c.1)
  have u := c.1.1
  rw [arrival,show 13-t%13=11-(11+t)%13 by omega,First,run_add]
  refine ⟨z.1,?_⟩
  intro j l
  by_cases e : j<t
  · exact (h.waiting (t:=j) (fun i r => c.2 i (by omega))).dark
  rw [show j=t+(j-t) by omega,run_add]
  exact z.2 (j-t) (by omega)

theorem Ready.forever (h : Ready x b) (s : ∀ i, ¬Low x b i) : Off x b := by
  intro i t
  have u := h.waiting (t:=t) (fun j _ => s j)
  cases i with
  | zero => simpa using u.dark
  | succ i => exact u.1.far i

theorem Ready.breaks (h : Ready x b) (c : Contact x b t) :
    Broken (run x) b (arrival t+1) := by
  have j := h.first c
  have u := c.1.1
  have ph : (11+arrival t)%13=11 := by unfold arrival; omega
  have atTime (i : Nat) (l : i≤arrival t) :=
    (rhythm h.1 i (fun r q => j.2 r (by omega))).current
  refine ⟨by unfold arrival; omega,?_,?_,?_⟩
  · rw [atTime _ (by omega),clock,show (11+(arrival t+1-13))%13=12 by unfold arrival;omega]
    decide
  · have g := (rhythm h.1 _ j.2).phase (u:=11) ph
    have e := g 1
    rw [Int.natCast_one] at e
    rw [run,step,e,j.1.1,j.1.2]
    decide
  intro i r
  rw [atTime _ (by omega),atTime _ (by omega),clock,clock,
    show (11+(i+13))%13=(11+i)%13 by omega]

theorem Low.earliest (l : Low x b t) : ∃ j, Contact x b j := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases e : ∃ i<t, Low x b i
    · obtain ⟨i,u,v⟩ := e
      exact ih i u v
    exact ⟨t,l,fun i u v => e ⟨i,u,v⟩⟩

theorem Ready.correct (h : Ready x b) :
    Failed (run x) b ↔ ∃ t, Low x b t := by
  constructor
  · intro f
    apply Classical.byContradiction
    intro a
    have q := repeats h.1 (h.forever (fun i v => a ⟨i,v⟩)) 0
    simp only [Int.natCast_zero,Int.mul_zero,Int.sub_zero] at q
    exact q f
  rintro ⟨_,a⟩
  obtain ⟨_,c⟩ := a.earliest
  exact (h.breaks c).fails

end Wake
end Rule30.Coupler
