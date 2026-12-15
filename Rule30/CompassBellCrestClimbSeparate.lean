import Rule30.CompassBellCrestClimbLate

/-!
Nonregularity persists after any specified number of unmarked
generations. A common suffix separates every two distinct left
halves. This applies to the literal source tapes and to the
stationary alarm as a predicate of those tapes.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Climb
open Pulse (Word)
open Ring.Peak

open Rise (scaled counts)

theorem reserved (h m n : Nat) : Ready (sample (scaled h m n)) h :=
  ready.mpr (Rise.reserved _ _ _)

theorem difference (h m n : Nat) : reaches (sample (scaled h m n)) ↔ m≠n := by
  rw [language,scaled,(counts _ _).1,(counts _ _).2]
  exact ⟨fun a e => a (by rw [e]),fun b e => b (Nat.mul_left_cancel (Nat.two_pow_pos _) e)⟩

theorem nonregular (h : Nat) {L : Word → Prop}
    (labels : ∀ m n,L (sample (scaled h m n)) ↔ reaches (sample (scaled h m n))) :
    ¬Color.regular L := by
  rintro ⟨S,⟨count⟩,init,step,flag,ok⟩
  let left (m : Nat) := feed (closed []++signs (List.replicate (2^h*m) true))
  let right (n : Nat) := feed (closed (List.replicate (2^h*n) false))
  let pos (m : Nat) := (left m).foldl step init
  have split (m n : Nat) : sample (scaled h m n)=left m++right n := by
    simp only [left,right,sample,scaled,Rise.pair,feed,closed,signs,List.map_append,
      List.flatMap_append,List.append_assoc]
  have distinguish (m n : Nat) : flag ((right n).foldl step (pos m))=true ↔ m≠n := by
    rw [show (right n).foldl step (pos m)=(sample (scaled h m n)).foldl step init
      by rw [split,List.foldl_append],ok,labels,difference]
  suffices count.size+1≤count.size by omega
  apply Triad.numbers (fun i => count.index (pos i)) _ _ (fun i _ => count.below _)
  intro i j _ _ eq
  have e := count.distinct _ _ eq
  apply Classical.byContradiction
  intro b
  have t := (distinguish i j).mpr b
  rw [e] at t
  exact (distinguish j j).mp t rfl

theorem sourceNonregular : ¬Color.regular reaches := nonregular 0 (fun _ _ => Iff.rfl)

theorem physicalNonregular :
    ¬Color.regular (fun w => Watched.alarm.eventually (code.row w)) :=
  nonregular 0 (fun _ _ => exact _)

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Climb
