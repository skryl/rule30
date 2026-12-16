import Rule30.FlareLookoutBeat

namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Lookout
open Center.Reverse (word short crop)
open Center (word_bit)
set_option Elab.async false

/-- All four observations at one fixed site, in chronological order. -/
def flash (x : Row) (t : Nat) := run x t 108=true ∧ run x (t+1) 108=false ∧
  run x (t+2) 108=false ∧ run x (t+3) 108=true

def initialFlash (x : Row) (t : Nat) := flash x t ∧ ∀ j<t, ¬flash x j

private theorem clear (t : Nat) :
    ¬ (pulse t=true ∧ pulse (t+1)=false ∧ pulse (t+2)=false ∧ pulse (t+3)=true) := by
  have a : ∀ i : Fin 11, ¬ (pulse i.val=true ∧ pulse (i.val+1)=false ∧
      pulse (i.val+2)=false ∧ pulse (i.val+3)=true) := by decide
  have q := a ⟨t%11,by omega⟩
  simpa [pulse,Nat.add_mod] using q

variable {x : Row} {t k : Nat}

theorem dark (h : Ready x) (g : waiting x k) (l : t<11*k+2) :
    ¬flash x t := by
  rw [flash,regular h g (by omega),regular h g (by omega),
    regular h g (by omega),regular h g (by omega)]
  exact clear t

theorem fast (h : Ready x) (g : waiting x k) (b : releaseAt x k) :
    initialFlash x (11*k+2) := by
  refine ⟨?_,fun _ l => dark h g l⟩
  have q := beat (again h g) (t:=5) (by decide) (Or.inr (by decide))
  rw [←run_add,(when h g).mp b] at q
  rw [flash,show 11*k+2+3=11*k+5 by omega,q,
    regular h g (by omega),regular h g (by omega),regular h g (by omega)]
  change pulse (11*k+2)=true ∧ pulse (11*k+3)=false ∧ pulse (11*k+4)=false ∧ _
  simp only [pulse,Nat.mul_add_mod_self_left]
  decide

theorem direct (h : Ready x) :
    (∃ i, flash x i) ↔ Column.detects x := by
  rw [allTicks h]
  constructor
  · rintro ⟨t,b⟩
    exact Classical.byContradiction fun e =>
      dark h (k:=t) (fun j _ u => e ⟨j,u⟩) (by omega) b
  rintro ⟨_,p⟩
  obtain ⟨k,g,b⟩ := earliestHit p
  exact ⟨_,(fast h g b).1⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Lookout
