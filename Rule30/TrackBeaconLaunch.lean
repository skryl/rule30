import Rule30.TrackBeaconGrowthResult

/-!
A different launch for the same eight appendants. Starting at phase 0
lets the two literal input bits independently select the two Y records.
When both are present the second is processed in the opposite phase.
This is a four-input restriction of the raw cyclic tag system.
-/
namespace Rule30.TrackBeaconLaunch
open DoubleRelay.Bobbin
open TrackSpool (table block many)
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 2500000

abbrev State := CTS.Config (Weave.program table)

def input (a b : Bool) : Word :=
  [false,false,false,false,a,b,false,false,false,false,false,false]
def source (a b : Bool) : State := CTS.initial (Weave.program table) (input a b)

def field (b : Bool) := Weave.middle (table.write true b)
def entry (a b : Bool) : State :=
  ⟨Weave.slot true,(if a then field false else []) ++ (if b then field true else [])⟩

def result (a b : Bool) (k : Nat) (y : Bool) : State :=
  ⟨Weave.slot (a == b), if a && b then many (block y) (2^(k+1)) else []⟩

theorem first (a b : Bool) :
    Code.pass (source a b)=entry a b := by cases a <;> cases b <;> rfl

theorem second (a b : Bool) :
    Code.pass (entry a b)=result a b 0 false := by cases a <;> cases b <;> rfl

theorem join (n : Nat) : Code.epoch (source true true) (2+n)=
    Code.epoch (TrackBeaconGrowth.source true true) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.add_succ,Code.epoch,Code.epoch,ih]

theorem live (k : Nat) (y : Bool) :
    Code.epoch (source true true) (2+(2*k+y.toNat))=result true true k y := by
  rw [join]
  exact TrackBeaconGrowth.both k y

theorem stopped (a b : Bool) (e : (a && b)=false) (n : Nat) :
    Code.epoch (source a b) (2+n)=⟨Weave.slot (a == b),[]⟩ := by
  induction n with
  | zero => rw [Nat.add_zero,Code.epoch,Code.epoch,Code.epoch,first,second,result,e];rfl
  | succ n ih => rw [Nat.add_succ,Code.epoch,ih];cases a <;> cases b <;> rfl

theorem rounds (a b : Bool) (k : Nat) (y : Bool) :
    Code.epoch (source a b) (2+(2*k+y.toNat))=result a b k y := by
  cases e : (a && b)
  · rw [stopped _ _ e,result,e];rfl
  obtain ⟨rfl,rfl⟩ := Bool.and_eq_true _ _ |>.mp e
  exact live _ _

theorem halt (a b : Bool) :
    Halts CTS.next CTS.halted (source a b) ↔ (a && b)=false := by
  rw [Code.boundary]
  constructor
  · rintro ⟨n,h⟩
    cases a <;> cases b <;> try rfl
    match n with
    | 0 | 1 => contradiction
    | n+2 =>
      apply False.elim
      apply TrackBeaconGrowth.never
      rw [Code.boundary]
      rw [Nat.add_comm,join] at h
      exact ⟨_,h⟩
  exact fun e => ⟨2+0,by rw [stopped _ _ e]⟩

end Rule30.TrackBeaconLaunch
