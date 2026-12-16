import Rule30.DoubleRelayBobbinTrackQuietAnchorStationCode

/-! One eight-phase program. A zero toggles the scanner. A one
writes 101 in its low state. Each generated 101 writes a new 101
from either starting state, so the empty and live branches separate
after precisely one pair of generations. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Four
open HiddenTile.Ivy.Fifo (Word line)
open TrackBeacon (clock)
set_option Elab.async false

def unit : Word := [true,false,true]
def relay : Weave.Machine :=
  ⟨fun _ b => !b,fun _ q b => if b && !q then unit else []⟩

def table := relay.compile
def source := Weave.program table
def header (z a b : Bool) : Word := [!a,a,!z,!b,b,z]
def data (n : Nat) (z a b : Bool) := header z a b ++ List.replicate n false
def packet (n : Nat) (z a b : Bool) := Weave.input (data n z a b)
def output (z a b : Bool) : Word :=
  (if a then [] else unit)++(if b=z then [] else unit)

theorem eight : source.size=8 := rfl

theorem size (n : Nat) (z a b : Bool) : (packet n z a b).length=8*(6+n) := by
  rw [packet,Weave.length,data,List.length_append,List.length_replicate]
  rfl

theorem head (z a b : Bool) :
    (relay.walk false false (header z a b)).2=output z a b := by
  cases z <;> cases a <;> cases b <;> rfl

private theorem tail (n : Nat) (q : Bool) :
    (relay.walk false q (List.replicate n false)).2=[] := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,Weave.Machine.walk]
    exact ih _

theorem produce (n : Nat) (z a b : Bool) :
    (relay.turn (false,data n z a b)).2=output z a b := by
  change (relay.walk false false (data n z a b)).2=_
  rw [data,Weave.Machine.append]
  dsimp only
  rw [tail,List.append_nil,head]

theorem regrow (p q : Bool) (z a b : Bool) :
    (relay.walk p q (output z a b)).2=output z a b := by
  cases z <;> cases a <;> cases b <;> cases q <;> rfl

theorem steady (n : Nat) (z a b : Bool) (j : Nat) :
    (Weave.state table (false,data n z a b) (j+1)).2=output z a b := by
  rw [table,Weave.Machine.simulated]
  induction j with
  | zero => exact produce _ _ _ _
  | succ j ih =>
    rw [Weave.Machine.state,Weave.Machine.turn,ih]
    exact regrow _ _ _ _ _

theorem none (z a b : Bool) : output z a b=[] ↔ a=true ∧ b=z := by
  cases z <;> cases a <;> cases b <;> decide

theorem small (z a b : Bool) : (Weave.input (output z a b)).length≤48 := by
  cases z <;> cases a <;> cases b <;> decide

theorem terminal (n : Nat) (z a b : Bool) :
    Halts CTS.next CTS.halted (CTS.initial source (packet n z a b)) ↔ a=true ∧ b=z := by
  change Weave.Stops table (false,data n z a b) ↔ _
  rw [Weave.terminal]
  constructor
  · rintro ⟨_|j,h⟩
    · change data n z a b=[] at h
      simp [data,header] at h
    rw [steady] at h
    exact (none _ _ _).mp h
  intro h
  exact ⟨1,(steady n z a b 0).trans ((none _ _ _).mpr h)⟩

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Four
