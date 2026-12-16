import Rule30.TrackClockMark

namespace Rule30.TrackClock

open DoubleRelay.Bobbin.Track
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass.Queue
open HiddenTile.Ivy.Fifo (Word line config cursor)
open ForwardLoom.Spur
set_option Elab.async false

variable {p : CTS.Program} {w P : Word} {k i j t n a b : Nat}

theorem sound (h : 0<P.length) (v : reports (stream P w)) :
    Weave.Stops (machine P).compile (false,w) := by
  apply Classical.byContradiction
  intro q
  have a (i : Nat) : line (Shape.table P) (Weave.input w) i≠[] :=
    fun d=>q ⟨i,d⟩
  obtain ⟨m,u,b,c⟩ := v
  exact q (Triple.sound h m ⟨realHigh (a m) u,realHigh (a (m+10)) b,
    realHigh (a (m+20)) c⟩)

theorem early (h : 0<P.length) (a : Approaches P w)
    (e : Weave.Stops (machine P).compile (false,w)) :
    ∃ j,hit (stream P w) j ∧ Ends (boundary P w) (j+30) := by
  obtain ⟨t,g⟩ := (a e).warning h
  exact ⟨t,triggered g,(a.thirty h t).mp g⟩

theorem exact (h : 0<P.length) (a : Approaches P w) :
    reports (stream P w) ↔ Weave.Stops (machine P).compile (false,w) := by
  refine ⟨sound h,fun e=>?_⟩
  obtain ⟨j,g,_⟩ := early h a e
  exact ⟨j,g⟩

variable (q : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n))

theorem binary :
    reports (strobes (Binary.source q) (Binary.input q s)) ↔
      Halts (Two.step q) (Two.stopped q) s :=
  (exact ((Weave.Counter.Small.symbols n).program_pos _) (Binary.approaches q s)).trans
    (Binary.correct q s)


theorem twin :
    reports (strobes (Twin.source q) (Twin.input q s)) ↔
      Halts (Two.step q) (Two.stopped q) s :=
  (exact ((Twin.symbols n).program_pos _) (Twin.approaches q s)).trans (Twin.correct q s)

theorem fixed :
    reports (Walker.time Fixed.source (Fixed.input q s).length
      (Fixed.encoding.row (Fixed.input q s))) ↔
      Halts (Two.step q) (Two.stopped q) s :=
  (exact (List.length_pos_iff.mpr Fixed.nonempty) (Fixed.approaches q s)).trans
    (Fixed.correct q s)

theorem fixedTwin :
    reports (Walker.time Twin.Fixed.program (Twin.Fixed.seed q s).length
      (Twin.Fixed.row q s)) ↔ Halts (Two.step q) (Two.stopped q) s :=
  (twin Universal.program (Universal.initial q s)).trans (Universal.fixed q s)


end Rule30.TrackClock
