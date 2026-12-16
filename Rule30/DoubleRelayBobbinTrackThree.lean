import Rule30.DoubleRelayBobbinTrackTripleSound

/-! A phase-independent halting certificate consisting of three
command bits at fixed relative offsets. The predicate never asks
whether the queue is empty, how long it is, or which phase is active. -/
namespace Rule30.DoubleRelay.Bobbin.Track
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

variable {P w : Word}

theorem Drain.warning (r : Drain P w) (g : 0<P.length) :
    ∃t,iterateSource CTS.next (boundary P w) t=Timing.warning P := by
  obtain ⟨t,n,hn,d⟩ := r
  refine ⟨t+(40*n-30),?_⟩
  rw [Code.plus,d]
  exact Timing.last30 P g n hn

theorem warn_ends (hP : 0<P.length) : Ends (Timing.warning P) 30 :=
  Timing.warn30 P hP

theorem Approaches.thirty (a : Approaches P w) (h : 0<P.length) (j : Nat) :
    iterateSource CTS.next (boundary P w) j=Timing.warning P ↔ Ends (boundary P w) (j+30) := by
  refine ⟨fun e => (warn_ends h).earlier e (by decide),fun t => ?_⟩
  obtain ⟨k,g⟩ := (a t.terminal).warning h
  have v := t.unique ((warn_ends h).earlier g (by decide))
  rw [show j=k by omega,g]

theorem warn_triple {x : CTS.Config (Shape.table P)} {j : Nat}
    (e : iterateSource CTS.next x j=Timing.warning P) : Triple x j := by
  unfold Triple High
  rw [Code.plus,Code.plus,e,Timing.warn10,show (20:Nat)=10+10 by rfl,
    Code.plus,Timing.warn10,Timing.singleton10]
  exact ⟨rfl,rfl,rfl⟩

theorem Approaches.signal (a : Approaches P w) (h : 0<P.length) :
    (∃j,Triple (boundary P w) j) ↔ Weave.Stops (machine P).compile (false,w) := by
  constructor
  · rintro ⟨j,t⟩
    exact Triple.sound h j t
  intro t
  obtain ⟨j,e⟩ := (a t).warning h
  exact ⟨j,warn_triple e⟩

variable {n : Nat} (p : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n))

theorem Binary.signal :
    (∃j,Triple (CTS.initial (Binary.source p) (Binary.input p s)) j) ↔
      Halts (Two.step p) (Two.stopped p) s :=
  ((Binary.approaches p s).signal ((Weave.Counter.Small.symbols n).program_pos _)).trans
    (Binary.correct p s)

theorem Twin.signal :
    (∃j,Triple (CTS.initial (Twin.source p) (Twin.input p s)) j) ↔
      Halts (Two.step p) (Two.stopped p) s :=
  ((Twin.approaches p s).signal ((Twin.symbols n).program_pos _)).trans (Twin.correct p s)

theorem Fixed.signal :
    (∃j,Triple (CTS.initial Fixed.source (Fixed.input p s)) j) ↔
      Halts (Two.step p) (Two.stopped p) s :=
  ((Fixed.approaches p s).signal (List.length_pos_iff.mpr Fixed.nonempty)).trans
    (Fixed.correct p s)

theorem Twin.Fixed.signal :
    (∃j,Triple (CTS.initial Twin.Fixed.program (Twin.Fixed.seed p s)) j) ↔
      Halts (Two.step p) (Two.stopped p) s :=
  (Twin.signal Universal.program (Universal.initial p s)).trans (Universal.fixed p s)

end Rule30.DoubleRelay.Bobbin.Track
