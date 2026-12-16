import Rule30.DoubleRelayBobbinTrackBurstContact

/-! Fixed-table specializations for direct and interpreted counter
machines. In particular the script table and detector size remain
unchanged as the permitted number of missed dates grows. -/
namespace Rule30.DoubleRelay.Bobbin.Track
open Rotor.Front.Pair.Compass
open Weave.Counter (Program)
set_option Elab.async false
variable {n : Nat} (p : Program (Fin n)) (s : Two.Config (Fin n))

theorem Binary.burst :
    (∃j,Burst (CTS.initial (source p) (input p s)) j (Weave.Counter.Small.symbols n).threshold) ↔
      Halts (Two.step p) (Two.stopped p) s := by
  obtain ⟨safe,h⟩ := Weave.Counter.Small.correct p s
  exact ((Weave.Counter.Small.symbols n).burst _ (Weave.Counter.Small.nonempty p) safe
    (Weave.Counter.Small.present s)).trans h

theorem Twin.burst :
    (∃j,Burst (CTS.initial (source p) (input p s)) j (symbols n).threshold) ↔
      Halts (Two.step p) (Two.stopped p) s := by
  obtain ⟨safe,h⟩ := compact_correct p s
  exact ((symbols n).burst _ (nonempty p) safe (present s)).trans h

theorem Fixed.burst :
    (∃j,Burst (CTS.initial source (input p s)) j (Weave.Counter.Small.symbols Universal.size).threshold) ↔
      Halts (Two.step p) (Two.stopped p) s :=
  (Binary.burst Universal.program (Universal.initial p s)).trans (Universal.fixed p s)

theorem Twin.Fixed.burst :
    (∃j,Burst (CTS.initial program (seed p s)) j 2686978) ↔
      Halts (Two.step p) (Two.stopped p) s := by
  have e := (Twin.burst Universal.program (Universal.initial p s)).trans (Universal.fixed p s)
  rw [Alphabet.threshold,base] at e
  exact e

end Rule30.DoubleRelay.Bobbin.Track

namespace Rule30.DoubleRelay.Bobbin.Script
open Rotor.Front.Pair.Compass Track
set_option Elab.async false
variable {n : Nat} (p : Table n) (s : State n)

theorem burst_width : alphabet.threshold=167938 := by rw [Alphabet.threshold,base]

theorem burst : (∃j,Burst (CTS.initial source (input p s)) j 167938) ↔
    Halts (Two.step p) (Two.stopped p) s := by
  obtain ⟨safe,h⟩ := Deck.correct program (initial p s)
  rw [←burst_width]
  exact (alphabet.burst machine (Deck.nonempty program) safe (Deck.present (initial p s))).trans
    (h.trans (correct p s))

def protectedInput (d : Nat) := alphabet.protectedInput machine (cells p s) d
def protectedBoard (d : Nat) := encoding.row (protectedInput p s d)

theorem original : protectedBoard p s 0=board p s := rfl

theorem protected_train (d : Nat) (miss : List Nat)
    (budget : miss.length<3*(d+(cells p s).length+1)) :
    Contact.Train 8 (Queue.data source).length (protectedBoard p s d) 167938 miss ↔
      Halts (Two.step p) (Two.stopped p) s := by
  obtain ⟨safe,h⟩ := Deck.correct program (initial p s)
  rw [←burst_width]
  exact (alphabet.burst_train machine (Deck.nonempty program) safe (Deck.present (initial p s))
    d miss budget).trans (h.trans (correct p s))

theorem train (miss : List Nat) (budget : miss.length<3*((cells p s).length+1)) :
    Contact.Train 8 (Queue.data source).length (board p s) 167938 miss ↔
      Halts (Two.step p) (Two.stopped p) s :=
  protected_train p s 0 miss (by omega)

theorem tolerate (d : Nat) (miss : List Nat) (budget : miss.length≤d) :
    Contact.Train 8 (Queue.data source).length (protectedBoard p s (d/3)) 167938 miss ↔
      Halts (Two.step p) (Two.stopped p) s :=
  protected_train p s (d/3) miss (by omega)

end Rule30.DoubleRelay.Bobbin.Script
