import Rule30.DoubleRelayBobbinTrack

/-! A growing orbit of the eight-rule compiler. Phase four on the
pair 01 emits two unequal records, of lengths 12 and 36. The pass
through those records emits two more pairs at the original phase. -/
namespace Rule30.TrackSpool
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
set_option Elab.async false

def pair : Word := [false,true]
def payload : Word := pair ++ pair
def machine := Track.machine payload
def table := machine.compile
def many (w : Word) : Nat → Word
  | 0 => []
  | n+1 => w ++ many w n
def block (y : Bool) :=
  if y then Weave.middle (pair.flatMap (table.write true)) else Weave.input pair
def letters (n : Nat) := many pair n
def prepared (n : Nat) := Weave.start table (true,letters n)
def source := prepared 1

theorem lengths : (block false).length=16 ∧ (block true).length=48 ∧
    (Weave.middle (table.write true false)).length=12 ∧
    (Weave.middle (table.write true true)).length=36 := by decide

theorem width (w : Word) (n : Nat) : (many w n).length=w.length*n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [many,List.length_append,ih,Nat.mul_succ,Nat.add_comm]

theorem active (n : Nat) :
    machine.walk true true (letters n)=(true,letters (n*2)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show letters (n+1)=pair++letters n from rfl,Weave.Machine.append,
      show machine.walk true true pair=(true,payload) from rfl]
    dsimp only
    rw [ih,Nat.succ_mul]
    rfl

theorem returned (n : Nat) :
    Code.pass (Code.pass (prepared n))=prepared (n*2) := by
  rw [prepared,Weave.first,Weave.second]
  change Weave.start _ (Weave.turn machine.compile (true,letters n))=_
  rw [Weave.Machine.exactly]
  exact congrArg (Weave.start table) (active n)

theorem even (k : Nat) :
    Code.epoch source (2*k)=prepared (2^k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.mul_succ,Code.epoch,Code.epoch,ih,returned,Nat.pow_succ]

theorem tape (n : Nat) (y : Bool) :
    (if y then Code.pass (prepared n) else prepared n)=
      (⟨Weave.slot true,many (block y) n⟩ : CTS.Config (Weave.program table)) := by
  unfold prepared
  cases y
  · suffices h : Weave.input (letters n)=many (block false) n from
      congrArg (fun w => (⟨Weave.slot true,w⟩ : CTS.Config (Weave.program table))) h
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [show letters (n+1)=pair++letters n from rfl,Weave.input,List.flatMap_append,
        ←Weave.input,←Weave.input,ih,many]
      rfl
  rw [if_pos rfl,Weave.first]
  suffices h : Weave.middle ((letters n).flatMap (table.write true))=many (block true) n from
    congrArg (fun w => (⟨Weave.slot true,w⟩ : CTS.Config (Weave.program table))) h
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show letters (n+1)=pair++letters n from rfl,List.flatMap_append,Weave.middle,
      List.flatMap_append,←Weave.middle,←Weave.middle,ih,many]
    rfl

theorem generation (k : Nat) (y : Bool) :
    Code.epoch source (2*k+y.toNat)=
      (⟨Weave.slot true,many (block y) (2^k)⟩ : CTS.Config (Weave.program table)) := by
  cases y
  · rw [Bool.toNat_false,Nat.add_zero,even];exact tape _ false
  rw [Bool.toNat_true,Code.epoch,even];exact tape _ true

theorem count (k : Nat) (y : Bool) :
    (Code.epoch source (2*k+y.toNat)).tape.length=(if y then 48 else 16)*2^k := by
  rw [generation,width]
  cases y
  · rw [lengths.1];rfl
  rw [lengths.2.1];rfl

theorem alive : ¬Halts CTS.next CTS.halted source := by
  rw [Code.boundary]
  rintro ⟨j,e⟩
  have a := Nat.two_pow_pos (j/2)
  rcases show j=2*(j/2)+false.toNat ∨ j=2*(j/2)+true.toNat by simp;omega with u|u
  · have l := count (j/2) false
    rw [←u,e] at l
    simp at l;omega
  have l := count (j/2) true
  rw [←u,e] at l
  simp at l;omega

end Rule30.TrackSpool
