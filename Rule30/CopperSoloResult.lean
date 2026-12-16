import Rule30.CopperSoloFlow

/-! One fixed meter seed and one bit of listener memory suffice on the supplied high-only stream for every finite two-counter program. The external transfer of those pulses remains an open physical obligation. -/
namespace Rule30.Copper.Solo
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass hiding gap
open HiddenTile.Ivy.Fifo (Word cursor line)
open Track (High)
open Track.Latch (machine Emitter initial seed table)
open Track.Latch.Clock (trace)
open Track.Latch.Bell (Tuned tick weight Adj valid Honest dates)
open TrackClock (gap starts strobes)
open ForwardLoom.Spur (heads)
open ForwardLoom.B75
open Rondo (Slot)
open Track.Latch.Bell (pin epoch rounds)
set_option Elab.async false
set_option maxRecDepth 6200

variable {P v : Word} {H : Prop} {i j k : Nat}

open Track.Latch.Bell (Lead)
variable {x : Row}

/-- The receiver is driven by external pulses on a second installation.
The first installation is an ordinary autonomous literal Rule 30 orbit. -/
structure Checks (x : Row) (P v : Word) (H : Prop) : Prop where
  detector : (∃n,reports x P v n) ↔ H
  exact : ∀n,reports x P v n ↔ ∃k,Slot P v true (40*k+20) ∧
    524288*n=524287+contact P v (40*(k+1))
  before : ∀n,reports x P v n → ∃k,Slot P v false (40*k) ∧
    524288*n=524287+contact P v (40*k) ∧ 524288*n+7<contact P v (40*k+1)
  every : H → ∃N,∀k,N≤k → ∃n,reports x P v n ∧ 524288*n=524287+contact P v (40*k)

theorem calendar (h : Emitter P v H) (u : Minuet.Regular P) (s : Slot P v true i) :
    ∃k,i=40*k+20 := by
  have a := Minuet.aligned_half h u (j:=i) ⟨true,s⟩
  have e : i%8=4 := Rondo.align h s
  exact ⟨i/40,by omega⟩

theorem monitor (t : Tuned P) (h : Emitter P v H) (a : Lead v) (u : Minuet.Regular P)
    (g : Meter.Ready x (Meter.slot 0)) : Checks x P v H := by
  have recur (y : H) : ∃N,∀k,N≤k → ∃n,reports x P v n ∧
      524288*n=524287+contact P v (40*k) := by
    obtain ⟨M,f⟩ := Minuet.stable h u y
    refine ⟨M+1,fun k l => ?_⟩
    have s : Slot P v false (40*(k-1)) := f _ (by omega)
    obtain ⟨n,b,c⟩ := at_half t h a g (Rondo.after s)
    rw [show 40*(k-1)+20+20=40*k by omega] at b
    exact ⟨n,c,b⟩
  refine ⟨⟨?_,?_⟩,?_,?_,recur⟩
  · rintro ⟨n,z⟩
    exact (follows t h a g z).1
  · intro y
    obtain ⟨M,f⟩ := recur y
    obtain ⟨n,z,_⟩ := f M (Nat.le_refl _)
    exact ⟨n,z⟩
  · intro n
    constructor
    · intro z
      obtain ⟨_,j,b,_,r,_⟩ := follows t h a g z
      obtain ⟨k,rfl⟩ := calendar h u b
      rw [show 40*k+20+20=40*(k+1) by omega] at r
      exact ⟨k,b,r⟩
    rintro ⟨k,b,r⟩
    obtain ⟨m,f,c⟩ := at_half t h a g b
    rw [show 40*k+20+20=40*(k+1) by omega] at f
    rw [show n=m by omega]
    exact c
  intro n z
  obtain ⟨_,j,b,c,p,q⟩ := follows t h a g z
  obtain ⟨k,rfl⟩ := calendar h u b
  rw [show 40*k+20+20=40*(k+1) by omega] at c p q
  exact ⟨k+1,c,p,q⟩

theorem script (g : Meter.Ready x (Meter.slot 0)) {n : Nat}
    (p : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n)) :
    Checks x Track.Latch.Script.P (Track.Latch.Script.word p s)
      (Halts (Two.step p) (Two.stopped p) s) :=
  monitor Track.Latch.Bell.tuned (Track.Latch.Script.correct p s)
    (Track.Latch.Bell.lead _ _ _) Minuet.valid g

theorem universal_receiver :
    ∃e : Encoding,∀n (p : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n)),
      Checks (e.row []) Track.Latch.Script.P (Track.Latch.Script.word p s)
        (Halts (Two.step p) (Two.stopped p) s) := by
  obtain ⟨e,g⟩ := Meter.stationary
  exact ⟨e,fun _ => script g⟩

end Rule30.Copper.Solo
