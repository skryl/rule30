import Rule30.FlareLookoutSplit
import Rule30.CompassQueueFlareColumnTime

namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Lookout
open Center.Reverse (word short crop)
open Center (word_bit)
set_option Elab.async false

def releaseAt (x : Row) (k : Nat) := fired (run x (11*(k+1)))
def waiting (x : Row) (k : Nat) := ∀ j<k, ¬releaseAt x j

variable {x : Row} {k : Nat}

theorem armed (h : Ready x) : Armed x (site 0) := by
  have e : Base x 103 141 := h.1
  change Base x 9 47 ∧ word x 9 4=8
  constructor
  · intro i l
    rw [e i (by omega),show 141+(i-103)=47+(i-9) by omega]
  rw [word,word,word,word,word,e _ (by decide),e _ (by decide),
    e _ (by decide),e _ (by decide)]
  decide

theorem again (h : Ready x) (g : waiting x k) : Ready (run x (11*k)) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    have u := g k (Nat.lt_succ_self _)
    rw [releaseAt,Nat.mul_succ,run_add] at u
    rw [Nat.mul_succ,run_add]
    exact reset (ih (fun j l => g j (by omega))) u

theorem prior (h : Ready x) (g : waiting x k) (t : Nat) (l : t<11*(k+1)) :
    ¬lit (run x t) := by
  have a := quiet (again (k:=t/11) h (fun j b => g j (by omega)))
    (t:=t%11) (by omega)
  rw [←run_add,Nat.div_add_mod] at a
  exact a

theorem event (h : Ready x) (g : waiting x k) (b : releaseAt x k) :
    first x (11*k+216) := by
  rw [releaseAt,Nat.mul_succ,run_add] at b
  exact first.shift (report (again h g) b) (fun t l => prior h g t (by omega))

theorem clock (h : Ready x) (g : waiting x k) (b : releaseAt x k) :
    Column.initialPair x (11*k+214) :=
  (Column.time (armed h)).mpr (event h g b)

theorem allTicks (h : Ready x) :
    Column.detects x ↔ ∃ j, releaseAt x j := by
  rw [Column.equivalence (armed h)]
  constructor
  · rintro ⟨t,v⟩
    apply Classical.byContradiction
    intro r
    exact prior h (k:=t) (fun j _ b => r ⟨j,b⟩) _ (by omega) v
  rintro ⟨j,b⟩
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases v : ∃ i<j, releaseAt x i
    · obtain ⟨i,l,u⟩ := v
      exact ih i l u
    exact (event h (k:=j) (fun i l u => v ⟨i,l,u⟩) b).rings

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Lookout
