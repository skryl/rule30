import Rule30.DoubleRelayBobbinTrack

/-! A recurrent family of the eight-appendant program with payload
101. Two eight-letter blocks exchange on every full turn. The live
half uses a one-letter or a three-letter append depending on the
current symbol. All arithmetic below is on the literal CTS. -/
namespace Rule30.TrackFugue
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
set_option Elab.async false

def payload : Word := [true,false,true]
def machine := Track.machine payload
def table := machine.compile
def tile (a : Bool) : Word := [a,!a,a,true,!a,a,!a,false]
def letters (w : Word) := w.flatMap tile
def exchange (w : Word) := w.map Bool.not
def turn (w : Word) (k : Nat) := if k%2=0 then w else exchange w
def start (w : Word) := Weave.start table (true,letters w)
def Y (a : Bool) := Weave.middle (table.write true a)
def ledger (v : Word) := v.flatMap Y

theorem cost (w : Word) :
    (Weave.input (letters w)).length=64*w.length ∧ (ledger (letters w)).length=160*w.length := by
  induction w with
  | nil => exact ⟨rfl,rfl⟩
  | cons a w ih =>
    have h : letters (a::w)=tile a++letters w := rfl
    have f : Weave.input (letters (a::w))=Weave.input (tile a)++Weave.input (letters w) := by
      rw [h,Weave.input,List.flatMap_append];rfl
    have g : ledger (letters (a::w))=ledger (tile a)++ledger (letters w) := by
      rw [h,ledger,List.flatMap_append];rfl
    have u : (Weave.input (tile a)).length=64 := by cases a <;> rfl
    have v : (ledger (tile a)).length=160 := by cases a <;> rfl
    rw [f,g,List.length_append,List.length_append,u,v,ih.1,ih.2,List.length_cons]
    omega

theorem one (a : Bool) : machine.walk true true (tile a)=(true,tile (!a)) := by
  cases a <;> rfl

theorem whole (w : Word) : machine.turn (true,letters w)=(true,letters (exchange w)) := by
  change machine.walk true true (letters w)=_
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [show letters (a::w)=tile a++letters w from rfl,Weave.Machine.append,one]
    dsimp only
    rw [ih]
    rfl

theorem next (w : Word) (k : Nat) : turn w (k+1)=exchange (turn w k) := by
  by_cases e : k%2=0
  · rw [turn,turn,if_neg (by omega),if_pos e]
  rw [turn,turn,if_pos (by omega),if_neg e,exchange,exchange,List.map_map]
  rw [show Bool.not ∘ Bool.not=id by funext b;cases b <;> rfl,List.map_id]

theorem size (w : Word) (k : Nat) : (turn w k).length=w.length := by
  unfold turn;split <;> simp [exchange]

theorem state (w : Word) (k : Nat) :
    machine.state (true,letters w) k=(true,letters (turn w k)) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Weave.Machine.state,ih,whole,next]

theorem at_X (w : Word) (k : Nat) : Code.epoch (start w) (2*k)=start (turn w k) := by
  unfold start table
  rw [Weave.at_round,Weave.Machine.simulated,state]

theorem at_Y (w : Word) (k : Nat) :
    (Code.epoch (start w) (2*k+1)).tape=ledger (letters (turn w k)) := by
  rw [Code.epoch,at_X,start,Weave.first]
  change Weave.middle ((letters (turn w k)).flatMap (table.write true))=_
  simp only [Weave.middle,ledger,Y,List.flatMap_assoc]
  rfl

theorem stops (w : Word) : Halts CTS.next CTS.halted (start w) ↔ w=[] := by
  change Weave.Stops machine.compile (true,letters w) ↔ _
  rw [Weave.Machine.terminal]
  constructor
  · rintro ⟨k,h⟩
    rw [state] at h
    change letters (turn w k)=[] at h
    have e := (cost (turn w k)).1
    rw [h,size,show Weave.input []=[] from rfl,List.length_nil] at e
    exact List.length_eq_zero_iff.mp (by omega)
  rintro rfl
  exact ⟨0,rfl⟩

end Rule30.TrackFugue
