import Rule30.DoubleRelayBobbinTrackNineteenQuiet

/-! The four inputs divide at the raw cyclic tag level. A single phase-five expansion includes nineteen output ones. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Nineteen
open HiddenTile.Ivy.Fifo (Word)
open Weave (State)
set_option Elab.async false
variable {x y : Bool} {s : State} {w : Word} {t j n : Nat}

def lock (x y : Bool) := if x then (if y then 568 else 824) else 1472
def population (x y : Bool) := if x then (if y then 38 else 10) else 19

private theorem same (u v : CTS.Config (Shape.table P))
    (e : u.phase.val=v.phase.val ∧ u.tape=v.tape) : u=v := by
  obtain ⟨i,w⟩ := u
  obtain ⟨j,t⟩ := v
  change i.val=j.val ∧ w=t at e
  rw [Fin.ext e.1,e.2]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 16000000 in
theorem reached (x y : Bool) (h : x || y) :
    iterateSource CTS.next (start x y) (lock x y)=boundary P (full (population x y)) := by
  apply same
  cases x <;> cases y <;> first | contradiction | decide +kernel

theorem running (x y : Bool) (h : x || y) : ¬Halts CTS.next CTS.halted (start x y) := by
  rintro ⟨t,e⟩
  have g : Alive (false,full (population x y)) := by
    refine ⟨_,rfl,?_,?_⟩ <;> cases x <;> cases y <;> decide
  apply survives g
  refine ⟨t,?_⟩
  change (iterateSource CTS.next (boundary P (full (population x y))) t).tape=[]
  rw [←reached x y h,←Code.plus,Nat.add_comm,Code.plus]
  exact Timing.sticky e _

def bit (x y : Bool) (j : Nat) :=
  (iterateSource CTS.next (start x y) j).tape.head?.getD false

theorem front (x y : Bool) (j : Nat) : bit x y j=true ↔ High (start x y) j := by
  rw [bit,High]
  cases (iterateSource CTS.next (start x y) j).tape.head? <;> simp

def bits (x y : Bool) (i : Nat) :=
  (bit x y (date i+10)).toNat + 2*(bit x y (date i)).toNat + 4*(bit x y (date i+20)).toNat

set_option maxRecDepth 30000 in
theorem triple : Triple (start false false) 330 := by
  rw [Triple,←front,←front,←front]
  decide +kernel

theorem stopped : Ends (start false false) 360 :=
  Stride.exactDate (P:=P) (w:=input false false) (j:=330) (by decide) triple (by decide)

theorem halts (x y : Bool) : Halts CTS.next CTS.halted (start x y) ↔ x=false ∧ y=false := by
  constructor
  · intro e
    by_cases q : (x || y)=true
    · exact False.elim (running x y q e)
    simpa using q
  rintro ⟨rfl,rfl⟩
  exact stopped.terminal

end Rule30.DoubleRelay.Bobbin.Track.Nineteen
