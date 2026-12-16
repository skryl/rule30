import Rule30.DoubleRelayBobbinTrackLatchEdgeEmitter
import Rule30.DoubleRelayBobbinTrackLatchDuoResult

/-! Changing the last input digit selects either an all-zero drain or
an invariant six-letter sweep with its own rightmost marker. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Duo.Pair
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

def payload : Word := [false,false,true]
def word (b : Bool) := Z 10 ++ [b]
def fixed : Word := Z 5 ++ [true]

theorem live (n : Nat) : (machine payload).state (false,word true) (n+1)=(true,fixed) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Weave.Machine.state,ih];rfl

theorem last : Edge.Last payload (word true) := by
  intro n u
  cases n with
  | zero => exact (Bool.false_ne_true u).elim
  | succ n => rw [live];rfl

theorem drained : (machine payload).state (false,word false) 4=(false,[false]) := rfl

theorem emitted (b : Bool) : Emitter payload (word b) (b=false) := by
  apply Edge.of_unit (by cases b <;> decide)
  cases b
  · exact ⟨fun _ => rfl,fun _ => ⟨4,by rw [drained];rfl⟩⟩
  constructor
  · rintro ⟨_|i,h⟩
    · exact False.elim ((show 11≠1 by decide) h)
    rw [live] at h
    exact False.elim ((show 6≠1 by decide) h)
  intro a
  contradiction

theorem edge (b : Bool) : ¬b=false → Edge.Last payload (word b) := by
  cases b
  · exact fun h => False.elim (h rfl)
  exact fun _ => last

theorem gap_detected (b lit : Bool) (d : Nat) :
    pair lit (pulses payload (word b) lit d) ↔ b=false :=
  pair_iff (P:=payload) rfl (emitted b) (edge b) lit d

theorem confirmed (b lit : Bool) (d bound : Nat) :
    (∃a c,bound≤a ∧ TrackChime.adjacent (pulses payload (word b) lit d) a c ∧
      a%7=(d+left lit)%7 ∧ c%7=(d+right lit)%7) ↔ b=false :=
  persists (P:=payload) rfl (emitted b) (edge b) lit d bound

end Rule30.DoubleRelay.Bobbin.Track.Latch.Duo.Pair
