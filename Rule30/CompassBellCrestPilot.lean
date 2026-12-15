import Rule30.CompassBellCrestPilotTable

/-!
The proof plan's two-bit pilot on every binary word. The new
installation allows either detector to watch every ordinary
tick, and includes a sound finite reader for all live frames.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Trial
open Pulse (Word)
open Plan (pilot)
open Ribbon (trigger)

def evaluate (w : Word) (d : Nat) := Aligned.frame pilot (pilot.start w) d

theorem correct : Deck.Correct evaluate := fun _ _ _ => rfl

def construction (upper : Bool) : pilot.Construction (id : Word → Word) :=
  deck.construction correct upper

theorem unaligned : ¬Aligned.Fits pilot := by
  intro h
  have a := h ⟨0,by decide⟩ (by decide)
  revert a;decide

theorem exact (w : Word) :
    (trigger.eventually (deck.code.row w) ↔
      Halts CTS.next pilot.marked (CTS.initial pilot.prog w)) ∧
    (Relay.alarm.eventually (deck.code.row w) ↔
      Halts CTS.next pilot.marked (CTS.initial pilot.prog w)) :=
  deck.exact correct w

theorem budget (w : Word) :
    deck.code.left.bits.length=143 ∧ deck.code.right.bits.length=2 ∧
    deck.code.start w=9 ∧
    (deck.code.data w).length=694+861*(7*max 1 w.length+w.length) := by
  have a := deck.budget w
  rw [Padded.offset,show Padded.blocks pilot deck.height=7 by decide,Nat.mul_comm (max 1 w.length)] at a
  exact a

theorem events {w : Word} {i : Nat} (h : Aligned.High (deck.requests w) i) :
    Early.First (deck.code.row w) 9 (11+286*i) ∧ Queue.Flare.first (deck.code.row w) (40+286*i) := by
  rw [Deck.encoded,Deck.address]
  exact Scope.fired ((Aligned.discrepancy _ w _).mpr h)

theorem quiet {w : Word} (g : true∉deck.requests w) :
    ¬trigger.eventually (deck.code.row w) ∧ ¬Relay.alarm.eventually (deck.code.row w) := by
  have q := Scope.quiet ((Aligned.clean _ w).mpr g)
  rw [Deck.encoded,Deck.address]
  exact ⟨q.1,fun ⟨_,e⟩ => q.2 ⟨_,(Relay.literal _).mp e⟩⟩

theorem thirdReport :
    Early.First (deck.code.row [true,false,false]) 9 2585 ∧
    Queue.Flare.first (deck.code.row [true,false,false]) 2614 := by
  have h : Aligned.High (deck.requests [true,false,false]) 9 := by
    refine ⟨by decide +kernel,?_⟩
    have g : ∀ i : Fin 9,(deck.requests [true,false,false])[i.val]?≠some true := by
      decide +kernel
    exact fun i l => g ⟨i,l⟩
  rw [show 2585=11+286*9 by decide,show 2614=40+286*9 by decide]
  exact events h

theorem silence :
    ¬trigger.eventually (deck.code.row [true,true,false]) ∧
    ¬Relay.alarm.eventually (deck.code.row [true,true,false]) := by
  have g : true∉deck.requests [true,true,false] := by decide +kernel
  exact quiet g

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Trial
