import Rule30.CompassBellCrestTempoFieldCarryHeadsClock

/-! A changed first reading changes the actual first source head
read at every later job, even after an arbitrary number of intervening
commands. The change to the second-date phase has the same effect. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Heads
open Pulse (Word)
open Phase (parity Touch job remaining contact)

theorem beyond (u p r : Word) (b e : Bool) (x : Row)
    (h : Ready x (count (u++b::(p++r))) (remaining (p++r)) ((parity u^^e)^^b)) :
    let w := u++b::(p++r)
    let g := u++b::p
    contact (run x (1668*p.length)) (spot w g) r.isEmpty (parity g^^e) (Phase.operand r) := by
  have y : remaining (p++r)=Phase.cards p++remaining r := by
    simp [remaining,Phase.cards]
  rw [y] at h
  have d := h.prefix (Phase.cards p)
  rw [Phase.fold,Phase.copied,time,Phase.cards,List.length_map] at d
  let w := u++b::(p++r)
  have z : Phase.deck (prep w)=Phase.leading (prep w) (warm w++(u++b::p))++remaining r := by
    simp [Phase.leading,Phase.deck,remaining,Phase.cards,prep,w]
  dsimp only [spot]
  rw [Phase.distance _ _ _ z]
  exact Phase.seenLater d

theorem firstChanges (u p r : Word) (b g e : Bool) :
    let w := u++b::(p++r)
    let i := stamp w (command w u)
    let x := run (rewrite (seed w) i (spot w u) g e) 568
    let k := u++b::p
    contact (run x (1668*p.length)) (spot w k) r.isEmpty (parity k^^e) (Phase.operand r) := by
  have h := advance (dataTouch u (p++r) b) g e
  change Ready _ _ _ ((Phase.toggle b).output _) at h
  rw [Phase.xor,Nat.add_sub_cancel,←(hits u (p++r) b).1] at h
  exact beyond u p r b e _ h

theorem nextChanges (u p r : Word) (b e : Bool) :
    let w := u++b::(p++r)
    let i := stamp w (command w u+1)
    let x := Phase.follow (seed w) i (spot w u) (parity u) e
    let k := u++b::p
    contact (run x (1668*p.length)) (spot w k) r.isEmpty (parity k^^e) (Phase.operand r) := by
  have h := ((dataTouch u (p++r) b).response e).2
  change Ready _ _ _ ((Phase.toggle b).output _) at h
  rw [Phase.xor,←(hits u (p++r) b).2] at h
  exact beyond u p r b e _ h

theorem rawChanges (u v : Word) (b e f : Bool) :
    let w := u++b::v
    FieldBeat.clock (history (seed w) (feed w u) (Phase.toggle b) (remaining v) false e f)
      (deadline w) ((parity w^^e)^^f) := by
  let w := u++b::v
  have h := Phase.dataRaw (warm w++u) v b e f
  dsimp only at h
  rw [List.append_assoc,clean] at h
  exact h

theorem rawProbe (w : Word) (e f : Bool) :
    FieldBeat.clock (history (seed w) (feed w w) Phase.last [] false e f)
      (deadline w) ((parity w^^e)&&(!f)) := by
  have h := Phase.probeRaw (prep w) e f
  rw [answer] at h
  exact h

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Heads
