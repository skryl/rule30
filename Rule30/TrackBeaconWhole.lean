import Rule30.TrackBeaconExtent

/-! Whole-row restarts inside the valid fixed eight-rule compiler
domains. The restarted program can be chosen in advance. Its first
counter can be made arbitrarily large. This strengthens the ordinary
raw-word restart argument to actual universal compiler outputs. -/
namespace Rule30.TrackBeacon
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
open Rotor.Front.Pair.Compass
open Ruler (frame)
set_option Elab.async false

abbrev Family (α : Type) :=
  (n : Nat) → (Fin n → Two.Instr (Fin n)) → Two.Config (Fin n) → α

structure Scheme where
  origin : Row
  date : Family Nat
  seed : Family Row
  installed : ∀n p s,seed n p s=frame origin (date n p s)
  large : ∀n p s,s.x≤date n p s

namespace Scheme

def beacon : Scheme where
  origin := clock.x
  date _ p s := age clock 0 Twin.Fixed.P (Twin.Fixed.seed p s)
  seed _ := install
  installed _ _ _ := by
    change frame clock.x (1*_)=_
    rw [Nat.one_mul]
    rfl
  large _ p s := Nat.le_trans (Extent.small p s) (Extent.beacon _ _)

def standard (q : CTS.Program) (u : Family Word) (l : ∀n p s,s.x≤(u n p s).length) :
    Scheme where
  origin := (Queue.panel q).e.seed
  date n p s := Queue.stamp q (u n p s)
  seed n p s := (Queue.code q).row (u n p s)
  installed _ _ _ := by rw [Queue.encoded,Queue.prepared]
  large n p s := Nat.le_trans (l n p s) (Extent.queue q _)

def span (P : Word) (u : Family Word) (l : ∀n p s,s.x≤(u n p s).length) :
    Scheme where
  origin := (TrackSignal.Span.clock P).x
  date n p s := (TrackSignal.Span.clock P).P*Queue.Binary.age 0 (u n p s)
  seed n p s := (TrackSignal.Span.code P).row (u n p s)
  installed _ _ _ := TrackSignal.Span.encoded ..
  large n p s := Nat.le_trans (l n p s) (Extent.span P _)

def binary := standard Fixed.source (fun _ => Fixed.input) (fun _ => Extent.fixed)
def twin := standard Twin.Fixed.program (fun _ => Twin.Fixed.seed) (fun _ => Extent.small)
def binarySpan := span Fixed.P (fun _ => Fixed.input) (fun _ => Extent.fixed)
def twinSpan := span Twin.Fixed.P (fun _ => Twin.Fixed.seed) (fun _ => Extent.small)

variable (d : Scheme) {m n : Nat}
  (p : Fin m → Two.Instr (Fin m)) (s : Two.Config (Fin m))
  (q : Fin n → Two.Instr (Fin n)) (r : Two.Config (Fin n))

theorem reaches (T : Nat) :
    ∃t x,T<t ∧ T<x ∧ frame (d.seed m p s) t=d.seed n q {r with x:=x} := by
  let x := d.date m p s+T+1
  let u := {r with x:=x}
  have h : d.date m p s+T+1≤d.date n q u := d.large n q u
  refine ⟨d.date n q u-d.date m p s,x,by omega,by unfold x;omega,?_⟩
  rw [d.installed,d.installed,←Ruler.add,Nat.add_sub_of_le (by omega)]

theorem alternating (T : Nat) :
    (∃t x,T<t ∧ T<x ∧ frame (d.seed m p s) t=d.seed 1 halt ⟨0,x,0⟩) ∧
    (∃t x,T<t ∧ T<x ∧ frame (d.seed m p s) t=d.seed 1 loop ⟨0,x,0⟩) :=
  ⟨d.reaches p s halt ⟨0,0,0⟩ T,d.reaches p s loop ⟨0,0,0⟩ T⟩

theorem impossible (event : Row → Prop) :
    ¬∀q : One,∀u,Later event (d.seed 1 q u) ↔ Halts (Two.step q) (Two.stopped q) u := by
  intro h
  let s : Two.Config (Fin 1) := ⟨0,0,0⟩
  obtain ⟨t,x,_,_,e⟩ := (d.alternating loop s 0).1
  obtain ⟨j,z⟩ := (h halt ⟨0,x,0⟩).mpr (stopsNow _)
  exact never s ((h loop s).mp ⟨t+j,by rw [Ruler.add,e];exact z⟩)

end Scheme
end Rule30.TrackBeacon
