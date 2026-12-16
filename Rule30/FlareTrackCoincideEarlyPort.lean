import Rule30.FlareTrackCoincideEarlyPins
import Rule30.DoubleRelayBobbinTrackNineteenBits

/-! A raw-data delivery condition starting in frame four. Three wires are compared separately, with no idle or skipped frame after startup. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Coincidence
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Flare.Coincide
set_option Elab.async false
variable {P w : Word} {q : CTS.Program} {x : Row} {d r n j : Nat}

namespace Early

variable {m t i : Nat}

def sourceBit (P w : Word) (j : Nat) :=
  (iterateSource CTS.next (boundary P w) j).tape.head?.getD false

def raw (P w : Word) (i : Nat) :=
  let j := Stride.date P w i
  (sourceBit P w (j+10)).toNat + 2*(sourceBit P w j).toNat + 4*(sourceBit P w (j+20)).toNat

theorem bitHigh : sourceBit P w j=true ↔ High (boundary P w) j := by
  rw [sourceBit,High]
  cases (iterateSource CTS.next (boundary P w) j).tape.head? <;> simp

theorem all : raw P w i=7 ↔ Triple (boundary P w) (Stride.date P w i) := by
  rw [Triple,←bitHigh,←bitHigh,←bitHigh]
  have e : ∀a b c : Bool,a.toNat+2*b.toNat+4*c.toNat=7 ↔
      b=true ∧ a=true ∧ c=true := by decide
  exact e _ _ _

/-- Four startup frames, then no skipped tests and no intervening reset. -/
def relay (x : Row) (m : Nat) (P w : Word) :=
  Coincide.Armed x m ∧
  (∀j<4,¬high (run x (11*j)) m) ∧
  ∀ i,openAt x m (4+i) → Coincide.Early.code (run x (11*(4+i))) m=raw P w i

theorem contacts (h : relay x m P w) (o : openAt x m (4+i)) :
    (left (run x (11*(4+i))) m=true ↔ High (boundary P w) (Stride.date P w i+10)) ∧
    (middle (run x (11*(4+i))) m=true ↔ High (boundary P w) (Stride.date P w i)) ∧
    (Coincide.Early.third (run x (11*(4+i))) m=true ↔ High (boundary P w) (Stride.date P w i+20)) := by
  rw [←bitHigh,←bitHigh,←bitHigh]
  have q : ∀a b c d e f : Bool,a.toNat+2*b.toNat+4*c.toNat=d.toNat+2*e.toNat+4*f.toNat →
      (a=true ↔ d=true) ∧ (b=true ↔ e=true) ∧ (c=true ↔ f=true) := by decide +kernel
  exact q _ _ _ _ _ _ (h.2.2 i o)

theorem reports (h : relay x m P w) :
    Column.detects x ↔ ∃i,Triple (boundary P w) (Stride.date P w i) := by
  have z : connected x m (fun j => left (run x (11*j)) m=true)
      (fun j => middle (run x (11*j)) m=true) (fun j => right (run x (11*j)) m=true) :=
    ⟨h.1,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩
  have u : Column.detects x ↔ ∃j,high (run x (11*j)) m := Coincide.reports z
  rw [u]
  constructor
  · rintro ⟨j,v⟩
    induction j using Nat.strongRecOn with
    | ind j ih =>
      by_cases b : ∃k,k<j ∧ high (run x (11*k)) m
      · obtain ⟨k,t,g⟩ := b
        exact ih k t g
      have q : 4≤j := Nat.le_of_not_gt (fun g => h.2.1 _ g v)
      obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le q
      have o := active (i:=4+i) z (fun k d f => b ⟨k,d,f⟩)
      rw [Coincide.Early.fires (o _ (Nat.le_refl _)),h.2.2 i o,all] at v
      exact ⟨i,v⟩
  rintro ⟨i,g⟩
  apply Classical.byContradiction
  intro b
  have o := active (i:=4+i) z (fun k _ f => b ⟨k,f⟩)
  apply b
  refine ⟨4+i,?_⟩
  rw [Coincide.Early.fires (o _ (Nat.le_refl _)),h.2.2 i o,all]
  exact g

theorem universal (p : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n))
    (h : relay x m Fixed.P (Fixed.raw p s)) :
    Column.detects x ↔ Halts (Two.step p) (Two.stopped p) s :=
  (reports h).trans (Stride.fixed p s)

end Early

end Rule30.DoubleRelay.Bobbin.Track.Coincidence
