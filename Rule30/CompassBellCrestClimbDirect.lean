import Rule30.CompassBellCrestClimbOffset

/-!
The first pass and the one possible misaligned pass each have
one direct comparison per marker position. Every pass starts
with one empty comparison, even if there are no markers.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Climb
open Pulse (Word)
open Dial (Stream Quiet)
open Aligned (roots)

def width (s : target.Frame) := 1+(markers (roots target s)).length
def direct (qs : List Phase) : Stream :=
  (false,false)::(markers qs).map (fun q => (q==target.mark,false))

theorem marker (qs : List Phase) : target.mark∈markers qs ↔ target.mark∈qs := by
  rw [markers,List.mem_filter,and_iff_left];decide

theorem directSize (qs : List Phase) : (direct qs).length=1+(markers qs).length := by
  rw [direct,List.length_cons,List.length_map,Nat.add_comm]

theorem directQuiet (qs : List Phase) : Quiet (direct qs) ↔ target.mark∉qs := by
  rw [←marker]
  constructor
  · intro h b
    have g := h (true,false) (List.mem_cons.mpr (.inr
      (List.mem_map.mpr ⟨_,b,by simp⟩)))
    contradiction
  intro h z l
  rcases List.mem_cons.mp l with e|e
  · rw [e]
  obtain ⟨q,m,rfl⟩ := List.mem_map.mp e
  change (q==target.mark)=false
  exact beq_eq_false_iff_ne.mpr (fun b => h (b ▸ m))

def Correct (s : target.Frame) (v : Stream) :=
  v.length=width s ∧ (Quiet v ↔ ¬target.reports s)

theorem correct (s : target.Frame) : Correct s (direct (roots target s)) := by
  rw [Correct,directSize,width,directQuiet,Aligned.reports]
  exact ⟨rfl,Iff.rfl⟩

theorem gone {s : target.Frame} (g : Spent s) : Correct s [(false,false)] := by
  have h := correct s
  rwa [direct,(empty g).1,List.map_nil] at h

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Climb
