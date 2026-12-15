import Rule30.CompassBellCrestTempoFieldCarryChime

/-! The initial literal and the Tag.first generated tape are unchanged.
Their interpretation here uses the new table. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Chime
open Pulse (Word)
open Recur
open Recur.Tag (z data pad tail piece guide fill input stage first second begin block bias phase reg blocks)

def start (w : Word) := cfg 0 (input w)

theorem exchange (f g : Bool → Word)
    (h : ∀b v,Path (cfg 0 (f b++v)) 32 (cfg 0 (v++g b))) (w v : Word) :
    Path (cfg 0 (w.flatMap f++v)) (32*w.length) (cfg 0 (v++w.flatMap g)) := by
  induction w generalizing v with
  | nil => simp [Path,go,iterateSource]
  | cons b w ih =>
    have p := ih (v++g b)
    rw [←List.append_assoc] at p
    have r := (h b (w.flatMap f++v)).then p
    rw [List.length_cons,show 32*(w.length+1)=32+32*w.length by omega]
    simpa only [List.flatMap_cons,List.append_assoc] using r

theorem dataStep (b : Bool) (v : Word) :
    Path (cfg 0 (Tag.data b++v)) 32 (cfg 0 (v++piece b)) := by
  have h := pass 0 (Tag.data b) v (by cases b <;> decide)
  rw [show batch 0 (Tag.data b)=piece b by cases b <;> decide,
    show (Tag.data b).length=32 by cases b <;> decide] at h
  exact h

theorem padStep (b : Bool) (v : Word) :
    Path (cfg 0 (pad b++v)) 32 (cfg 0 (v++fill b)) := by
  have h := pass 0 (pad b) v (by cases b <;> decide)
  rw [show batch 0 (pad b)=fill b by cases b <;> decide,
    show (pad b).length=32 by cases b <;> decide] at h
  exact h

theorem tailStep (v : Word) :
    Path (cfg 0 (tail++v)) 32 (cfg 0 (v++guide)) := pass 0 tail _ (by decide)

theorem write (w : Word) : Path (start w) (Tag.first w) (cfg 0 (stage w)) := by
  have p := exchange Tag.data piece dataStep w (tail++w.flatMap pad)
  rw [List.append_assoc] at p
  have r := p.then (tailStep _)
  rw [List.append_assoc] at r
  have s := r.then (exchange pad fill padStep w (w.flatMap piece++guide))
  rw [List.append_assoc,show 32*w.length+32+32*w.length=Tag.first w by unfold Tag.first;omega] at s
  exact s

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Chime
