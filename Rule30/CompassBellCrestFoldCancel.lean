import Rule30.CompassBellCrestFoldReset

/-!
A diagnostic change at just one site cancels the late report.
It leaves the timing and behavior of the whole remainder intact.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Fold
open HiddenTile
open Difference (detector firstAt)
open Restart (reset)

def cut (x : Row) := reset (run x 24004)

variable {x : Row} {u : Letters} {k : Nat} {b : Bool}

theorem tieBit (p : Holds ((b,b)::u) x) : run x 24004 (-2)=false := by
  change Restart.State (job (b,b)::jobs u) x at p
  have e := Restart.prepared p
  cases b <;> exact e.lowBit (by decide)

theorem reportBit (p : Holds ((true,false)::u) x) :
    run x 24004 (-2)=true ∧ firstAt x 24020 := by
  refine ⟨?_,pulse (b:=true) p⟩
  change Restart.State (job (true,false)::jobs u) x at p
  exact (Restart.prepared p).highBit (by decide)

theorem cancel (p : Holds ((true,false)::u) x) :
    Holds u (run (cut x) 17065) ∧ ∀ t<17065, ¬detector.fires (run (cut x) t) := by
  change Restart.State (job (true,false)::jobs u) x at p
  have e := Restart.prepared p
  have l : (job (true,false)).threshold<(job (true,false)).word.count true := by decide
  have s : Restart.gap (Restart.width (jobs u))=17065 := by rw [radius];decide
  rw [←s]
  exact ⟨e.restored l,e.silent l (Restart.safe _)⟩

theorem off (p : Holds ((true,false)::u) x) (e : Flat u) :
    ¬detector.eventually (cut x) := by
  obtain ⟨h,g⟩ := cancel p
  rintro ⟨t,l⟩
  by_cases small : t<17065
  · exact g _ small l
  apply quiet h e
  exact ⟨t-17065,by rwa [←run_add,Nat.add_sub_of_le (by omega)]⟩

theorem retarget (p : Holds ((true,false)::u) x) (e : Event u k b) :
    firstAt (cut x) (17065+whenAt k b) := by
  obtain ⟨h,g⟩ := cancel p
  exact (Restart.resumeTime g).mpr ⟨_,rfl,physical h e⟩

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Fold
