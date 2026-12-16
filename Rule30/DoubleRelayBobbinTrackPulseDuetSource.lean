import Rule30.PentaNeedleRun
import Rule30.DoubleRelayBobbinTrackPulseLoop

/-! A two-cell tape emits exactly one new digit. On high the tape
returns to its starting configuration, including the program counter. -/
namespace Rule30.DoubleRelay.Bobbin.Track.PulseGap.Duet
open HiddenTile.Ivy.Fifo (Word line)
open Penta
set_option Elab.async false

def program : CTS.Program where
  size := 3
  positive := by decide
  rules i := match i.val with
    | 0 => [true]
    | 1 => [false]
    | _ => [true,false]

def tape (a : Bool) := [a,!a]
def initial (a : Bool) := CTS.initial program (tape a)
def stream (a : Bool) := line program (tape a)

theorem issued (a : Bool) :
    Veil.issue program 0 a ++ Veil.issue program 1 (!a)=[a] ∧
    stream a 1=(!a)::Veil.issue program 0 a ∧ stream a 2=[a] := by
  cases a <;> exact ⟨rfl,rfl,rfl⟩

theorem returns (n : Nat) :
    iterateSource CTS.next (initial true) (n+3)=iterateSource CTS.next (initial true) n := by
  rfl

theorem exhausts (a : Bool) : Halts CTS.next CTS.halted (initial a) ↔ a=false := by
  cases a with
  | false => exact iff_of_true ⟨3,rfl⟩ rfl
  | true =>
    suffices ∀n, ¬CTS.halted (iterateSource CTS.next (initial true) n) from
      iff_of_false (fun ⟨n,h⟩ => this n h) (by decide)
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases l : n<3
      · exact (by decide +kernel : ∀i : Fin 3,stream true i.val≠[]) ⟨n,l⟩
      obtain ⟨k,rfl⟩ := show ∃k,n=k+3 from ⟨n-3,by omega⟩
      rw [returns]
      exact ih _ (by omega)

/-- Little-endian literals, differing only on the fourth cell. -/
def wire (a : Bool) := if a then 70 else 78
def rank (i : Nat) := if i=0 then 3 else if i=1 then 2 else 0
def time (t : Nat) := 2+2*t
def scene (x : Row) (d : Nat) : Needle.View :=
  fun t i => run x (time t) (↑d+↑(time t)+↑(rank i))
def visit (x : Row) (d : Nat) := Needle.walk program (scene x d) 2
def second (a : Bool) := if a then 20 else 8
def written (a : Bool) := if a then 8 else 24

def loaded (a : Bool) (x : Row) (d : Nat) := Packet.Has x d 152 (wire a)

variable {x : Row} {a : Bool} {d : Nat}

def key (a : Bool) (k : Nat) : Bool := if k=0 then a else !a

private theorem rankLt (k : Nat) : rank k<4 := by unfold rank; split <;> first | decide | split <;> decide

private theorem circuit : ∀a : Bool,∀t : Fin 37,∀k : Fin 3,
    2^k.val ∣ t.val →
    (Packet.evolve (wire a) (time t.val)).testBit (rank k.val)=(key a k.val ^^ t.val.testBit k.val) := by
  decide +kernel

theorem polarity (g : loaded a x d) (t k : Nat) (l : t≤36) (n : k<3) (e : 2^k ∣ t) :
    scene x d t k=(key a k ^^ t.testBit k) := by
  unfold scene
  rw [← Packet.Has.after g (time t) (m:=4) (by unfold time;omega) _ (rankLt _)]
  exact circuit a ⟨t,by omega⟩ ⟨k,n⟩ e

theorem start (g : loaded a x d) : Needle.Loaded (scene x d) (tape a) := by
  intro i l
  change i<2 at l
  rw [polarity g _ _ (by decide) (by omega) (Nat.dvd_zero _)]
  match i with
  | 0 => cases a <;> rfl
  | 1 => cases a <;> rfl

theorem generated (g : loaded a x d) :
    run x 74 (↑d+74)=a := by
  have p := polarity g 36 2 (by decide) (by decide) (by decide)
  rw [show (key a 2 ^^ (36:Nat).testBit 2)=a by cases a <;> rfl] at p
  unfold scene at p
  rw [show rank 2=0 by rfl,Int.natCast_zero,Int.add_zero] at p
  exact p

end Rule30.DoubleRelay.Bobbin.Track.PulseGap.Duet
