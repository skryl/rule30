import Rule30.WatchHeadCanalMeterTrigger
import Rule30.WatchHeadCanalAnthemResult

/-! The growing Anthem Queue generates the packet on an unedited
run. Increasing its distance by 26 links allows 129 additional
complete laps at the receiver. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter

def distance (n : Nat) := 26*n+25
def laps (n : Nat) := 129*n+179
def lastStation (n : Nat) := 1441+129*(distance n-1)
def source (n : Nat) (a : Bool) := Anthem.board (distance n) a
def diagnostic (n : Nat) (u : Anthem.Choices) := Anthem.path (distance n) u

variable (n : Nat)

private theorem phase {x : Row} {t : Nat} (a : Lower x (site (distance n)) t) :
    Lower x 41 (11+t) := by
  have h := Fork.westward a (distance n-1)
  rw [show site (distance n)-41*↑(distance n-1:Nat)=41 by unfold site distance;omega] at h
  exact h.phase (by unfold distance;omega)

theorem arrival :
    First (source n true) 41 (lastStation n) ∧
    Pulse (run (source n true) (lastStation n)) 41 := by
  have q := Anthem.packet (distance n)
  have p := deliver q.1 q.2 (distance n-1)
  rw [show site (distance n)-41*↑(distance n-1:Nat)=41 by unfold site distance;omega] at p
  exact p

theorem positive : Trigger (run (source n true)) (laps n) := by
  obtain ⟨h,q⟩ := arrival n
  refine triggered ?_ q (fun i => run_add _ _ _) (by unfold lastStation distance laps;omega)
  intro t l
  induction t with
  | zero => exact phase n (lower _ _ _)
  | succ t ih => exact (ih (by omega)).next (h.2 t (by omega))

theorem quiet (u : Anthem.Choices) (v : u≠Anthem.allHigh) :
    Clear (diagnostic n u) := fun t => phase n (Anthem.stays _ _ v t)

theorem negative : Clear (run (source n false)) := by
  rw [source,←Anthem.ordinary]
  exact quiet n (Anthem.real false) (by decide)

theorem verdict (u : Anthem.Choices) :
    (∃t,alarm (diagnostic n u) t) ↔ u=Anthem.allHigh := by
  by_cases h : u=Anthem.allHigh
  · rw [h,diagnostic,Anthem.genuine]
    exact iff_of_true ⟨_,(positive n).release.2.2.2.2.2.1⟩ rfl
  exact iff_of_false (fun ⟨t,e⟩ => (quiet n u h).active.2.2 t e) h

theorem result (a : Bool) :
    ((∃t,alarm (run (source n a)) t) ↔ Anthem.marked a) ∧
    (Binary.Report (Anthem.sender (distance n) a) Anthem.shape 1 1 0 ↔ Anthem.marked a) := by
  have s := verdict n (Anthem.real a)
  rw [diagnostic,Anthem.ordinary,show Anthem.real a=Anthem.allHigh ↔ a=true by cases a <;> decide] at s
  rw [Anthem.tag]
  exact ⟨s,Anthem.start _ _⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter
