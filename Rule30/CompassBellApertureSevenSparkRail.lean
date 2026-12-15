import Rule30.CompassBellApertureSevenHarbor

/-!
Move the active station east by one spatial skew. The original
detector is then looking at the periodic part of the clock rail.
It stays silent through all fifteen phases, forever.
-/
namespace Rule30.Watched.Control.Seven.Edge.Spark
open FeedRail
open Harbor (detector)

def quietRow := shift 143 (run (Harbor.seed true) 3)
def wall (t y : Nat) := shift 143 (build (Harbor.rail t) y)

theorem support {s : Row} {b : Bool} (h : Harbor.Ready s b) (u : Nat) :
    ∃ y,run s u=build (Harbor.rail (u%15)) y := by
  let n := u/15
  let j := u%15
  have f := h.all Spring.unedited n
  rw [Harbor.normal] at f
  obtain ⟨x,k,v⟩ := f
  obtain ⟨l,_⟩ := Harbor.cycle k
  obtain ⟨d,m⟩ := Harbor.walk l
  have z : u=15*n+j := by unfold n j;omega
  change ∃ y,run s u=build (Harbor.rail j) y
  rw [z,run_add,v]
  rcases Nat.lt_trichotomy j 13 with e|e|e
  · obtain ⟨y,g⟩ := m j e
    rw [Nat.zero_add] at g
    exact ⟨_,g⟩
  · rw [e]
    exact ⟨_,d⟩
  have q : j=14 := by unfold j at *;omega
  rw [q,run,d,Nat.zero_add,Harbor.move 13 _ (by simp [show Harbor.clock 13=true by decide])]
  exact ⟨_,rfl⟩

theorem phase (u : Nat) : ∃ y, run quietRow u=wall ((3+u)%15) y := by
  obtain ⟨y,h⟩ := support (Harbor.start true) (3+u)
  rw [quietRow,moved,←run_add,h]
  exact ⟨_,rfl⟩

private theorem absent (t : Fin 15) :
    ¬(Harbor.rail t 145=false ∧ Harbor.rail t 144=false ∧ Harbor.rail t 143=true ∧
      Harbor.rail t 142=false ∧ Harbor.rail t 141=true ∧ Harbor.rail t 140=true) := by
  revert t
  decide +kernel

theorem silent (u : Nat) : ¬detector.fires (run quietRow u) := by
  obtain ⟨y,e⟩ := phase u
  rw [e,Harbor.word]
  exact absent ⟨(3+u)%15,by omega⟩

theorem forever : ¬detector.eventually quietRow := by
  rintro ⟨u,h⟩
  exact silent u h

theorem waiting (n : Nat) : ∃ y, run quietRow (15*n)=wall 3 y := by
  obtain ⟨y,e⟩ := phase (15*n)
  rw [show (3+15*n)%15=3 by omega] at e
  exact ⟨_,e⟩

end Rule30.Watched.Control.Seven.Edge.Spark
