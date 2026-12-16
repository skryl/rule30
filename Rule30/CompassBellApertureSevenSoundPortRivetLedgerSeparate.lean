import Rule30.CompassBellApertureSevenSoundPortRivetLedgerPatch
import Rule30.CompassBellApertureSevenSoundPortRivetLedgerSquare

/-! At a fixed physical length, arbitrarily many prefix values
are distinguished in pairs by common suffixes. Both members of
each pair satisfy the ordering promise and have completed the
chosen number of comparison passes without a mismatch. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Ledger

theorem distinguish (x y : Nat → Nat → Data) {L : Data → Prop}
    (q : ∀m i j,i≤j → j≤m → (L (x m i++y m j) ↔ i≠j)) : ¬Compass.Ring.Peak.Color.regular L := by
  rintro ⟨S,⟨count⟩,init,f,flag,ok⟩
  let m:=count.size
  let pos i:=(x m i).foldl f init
  have d (i j : Nat) (a : i≤j) (b : j≤m) :
      flag ((y m j).foldl f (pos i))=true ↔ i≠j := by
    rw [show (y m j).foldl f (pos i)=(x m i++y m j).foldl f init by rw [List.foldl_append],
      ok,q m i j a b]
  have inject (i j : Nat) (a : i≤j) (b : j≤m) (u : pos i=pos j) : i=j := by
    apply Classical.byContradiction
    intro e
    have l := (d i j a b).mpr e
    rw [u] at l
    exact (d j j (by omega) b).mp l rfl
  suffices m+1≤m by omega
  apply Compass.Triad.numbers (fun i=>count.index (pos i)) _ _ (fun _ _=>count.below _)
  intro i j a b u
  have e := count.distinct _ _ u
  by_cases l : i≤j
  · exact inject i j l (by omega) e
  exact (inject j i (by omega) (by omega) e.symm).symm

theorem raw (n h : Nat) {L : Data → Prop}
    (ok : ∀m i j,i≤j → j≤m →
      (L (patch n (batch h m j) (batch h m i)) ↔
        Sound.alarmBit.eventually (compare n (batch h m j) (batch h m i)))) :
    ¬Compass.Ring.Peak.Color.regular L := by
  apply distinguish (fun m i=>low n (batch h m i) (batch h m i))
    (fun m j=>high n (batch h m j) (batch h m j))
  intro m i j a b
  rw [←split n (batch h m j) (batch h m i) (by
    rw [fixed _ _ _ b,fixed _ _ _ (by omega)]),ok m i j a b,label _ _ _ _ _ a,ne_comm]

theorem tape (h : Nat) {L : Data → Prop}
    (ok : ∀m i j,i≤j → j≤m →
      (L (source (batch h m j) (batch h m i)) ↔
        exhausts (batch h m j) (batch h m i))) : ¬Compass.Ring.Peak.Color.regular L := by
  apply distinguish (fun m i=>field (batch h m (m-i))++divider)
    (fun m j=>field (batch h m (m-j))++finishSlot)
  intro m i j a b
  rw [←List.append_assoc,←source,ok m (m-j) (m-i) (by omega) (by omega),halts,ones,ones]
  constructor
  · exact fun z e=>z (by rw [e])
  intro g e
  have := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos h) e
  omega

end Ledger

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
