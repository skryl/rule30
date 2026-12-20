import Rule30.LampStopOctaveMeterStreamCausal

/-!
One finite literal bank, any number of intermediate contacts and a
single stationary alarm. Every contact theorem quantifies over a split
of the same input stream. None of the ordinary rows uses a runtime edit.
-/
namespace Rule30.LampStop.Octave.Meter.Stream
open HiddenFollow.Pair (Bits replace)
open HiddenTile.Restart (Past)
open HiddenTile.Relay (put)
open Grid.Revisit.PhaseCounter.Delay
open Latch (First)
open Latch.Select (probe)

def bank (N : Nat) (q w : Bits) (u : List Event) :=
  Latch.Select.launch (port 742 (capacity N) u) (plate 742 (capacity N) u) q w

variable {N k : Nat} {q w : Bits}

theorem prepared (N : Nat) (q w : Bits) (u : List Event) :
    Installed (bank N q w u) 742 (capacity N) u :=
  installed (Latch.Select.west _ _ _ _) (enough (by omega))

theorem selected (w : Bits) (u : List Event) (a : First q k) (l : k<N) :
    Active (bank N q w u) 742 (capacity N) (number N k (w k)) true u := by
  obtain ⟨b,c⟩ := partition N k (w k) l
  refine ⟨prepared _ _ _ _,b,_,_,Latch.Select.active _ _ w a,?_,rfl⟩
  rw [base,c,show HiddenFollow.Phase.Tally.mark .low=500 by rfl]
  omega

theorem absent (N : Nat) (w : Bits) (u : List Event) (a : ∀i,q i=false) (t : Nat) :
    ¬detector.fires (run (bank N q w u) t) :=
  (prepared _ _ _ _).quiet (Latch.Select.absent _ _ _ a) t

theorem exterior (h : finite N q w) (u : List Event) :
    Past (bank N q w u) (-519-4*↑(cutoff 742 (capacity N) u)) ∧
    ∀r,port 742 (capacity N) u+764+7020*↑N≤r →
      bank N q w u r=Latch.Select.stock (r-(port 742 (capacity N) u+764)) :=
  ⟨(prepared _ _ _ _).exterior,Latch.Select.east _ _ _ _ _ h⟩

theorem alarm (h : finite N q w) (u : List Event) :
    detector.eventually (bank N q w u) ↔
      ∃k,k<N ∧ First q k ∧ 0<level true (number N k (w k)) u := by
  constructor
  · intro hit
    rcases pick q N with ⟨k,l,a⟩ | a
    · exact ⟨k,l,a,(selected w u a l).alarm.mp hit⟩
    have z (k : Nat) : q k=false := by
      by_cases b : k<N
      · exact a _ b
      exact (h k (by omega)).1
    exact False.elim (absent N w u z _ hit.choose_spec)
  rintro ⟨k,l,a,g⟩
  exact (selected w u a l).alarm.mpr g

theorem input (w : Bits) (u : List Event) (a : First q k) (l : k<N) :
    let x := bank N q w u
    let i := probe (port 742 (capacity N) u) k
    x i=w k ∧ ∀d,detector.eventually (put x i d) ↔ 0<level true (number N k d) u := by
  refine ⟨Latch.Select.raw _ _ _ _ _,?_⟩
  intro d
  dsimp only [bank]
  rw [Latch.Select.edit]
  have g := (selected (replace w k d) u a l).alarm
  rw [show replace w k d k=d by simp [replace]] at g
  exact g

theorem comparison (w : Bits) (u v : List Event) (a : First q k) (l : k<N) :
    let y := u++.check::v
    let B := capacity N
    let X := number N k (w k)
    let g := size B y
    let t := date 742 B g X true u
    Contact (bank N q w y) (station 742 B u v) t g (level true X u) (level true X y) :=
  (selected w (u++.check::v) a l).compare (u:=u) (v:=v) (by omega)

end Rule30.LampStop.Octave.Meter.Stream
