import Rule30.CompassBellCrestTempoFieldCarryCodaCode

/-! Every digit alarm, and every marked onset through the last productive
contact, with no spurious report after the transition into stock. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Coda
open Pulse (Word)
open Recur
open Choral
open Lilt (pulse)
open Rule30.HiddenTile
open Routing.Op (LeftEq Pins)


def occurs (x : Row) := ∃t,sound (run x) t
def detects (x : Row) := ∃t,reports (run x) t
def visit (w : Word) (k : Nat) :=
  Chime.target.marked (Chime.go (Duet.entry w) (Chime.date (Duet.tape (Duet.data w)) k+1))

theorem during (k n : Nat) : pulse k≤reach n ↔ k≤n := by
  unfold pulse reach Recur.anchor period
  omega

theorem pings (w : Word) (d t : Nat) :
    sound (run ((code d).row w)) t ↔
      ∃k,k≤last w d ∧ t=pulse k ∧ visit w k ∧ ¬visit w (k-1) ∧ 2≤k := by
  rw [launch,compact]
  change (t≤reach (last w d) ∧ Ping.test (run (Duet.row w)) 1 t) ↔ _
  have p (k : Nat) : Choral.raw (Duet.row w) k=true ↔ visit w k :=
    (Duet.visits w k).2.2.2.2.symm
  rw [Duet.row,Duet.ping]
  unfold Duet.row at p
  simp only [p]
  constructor
  · rintro ⟨l,k,rfl,a⟩
    exact ⟨k,(during _ _).mp l,rfl,a⟩
  rintro ⟨k,l,rfl,a⟩
  exact ⟨(during _ _).mpr l,k,rfl,a⟩

theorem events (w : Word) (d t : Nat) :
    reports (run ((code d).row w)) t ↔ Duet.alarm (run (Duet.row w)) t := by
  rw [launch,(tracks _ _).events,reports]
  constructor
  · exact fun g => g.2.1
  intro h
  obtain ⟨i,rfl,v⟩ := (Duet.stream _ _ _).mp h
  have p := Duet.below _ v
  refine ⟨(during _ _).mpr ?_,h,openAt (Choral.activated _ _).1 _⟩
  unfold last Duet.index
  omega

theorem correct (w : Word) (d : Nat) :
    SparseTag.Reaches (CTS.initial SparseTag.program w) ↔ occurs ((code d).row w) := by
  constructor
  · intro h
    obtain ⟨i,_,p,_,_,q,_⟩ := Duet.byWhen w h
    refine ⟨pulse (Duet.turnAt (Duet.west (Duet.data w)) i),?_⟩
    rw [launch,compact]
    refine ⟨(during _ _).mpr ?_,q⟩
    have e := Duet.below _ p.2
    unfold last Duet.turnAt Duet.index
    split <;> omega
  rintro ⟨t,q⟩
  rw [launch,compact] at q
  exact (Duet.actual w).mpr ⟨t,q.2⟩

theorem decisions (w : Word) (d : Nat) :
    SparseTag.Reaches (CTS.initial SparseTag.program w) ↔ detects ((code d).row w) := by
  simp only [detects,events]
  exact Duet.correct w

theorem converted (w : Word) (d : Nat) :
    Halts CTS.next Chime.target.marked (Duet.entry w) ↔ occurs ((code d).row w) :=
  (Duet.source w).symm.trans (correct w d)

theorem nonregular (d : Nat) :
    ¬Rotor.Front.Pair.Compass.Ring.Peak.Color.regular (fun w => occurs ((code d).row w)) :=
  SparseTag.nonregular (fun _ _ => (correct _ d).symm)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Coda
