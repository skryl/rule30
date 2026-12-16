import Rule30.DoubleRelayBobbinTrackSoloFrame
import Rule30.DoubleRelayBobbinTrackRetrySparseSingleEarly

/-! The same unbounded integer supplies the command address, the already read input prefix and, after the input boundary, the current queue. The finite frame recognizer removes the otherwise ambiguous equality case. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open Queue.Diagonal (Column column)
set_option Elab.async false

open Retry.Sparse hiding cursor
open Retry.Sparse.Single (credit cursor)

def complete (f : End.Code) (z : Nat) : Bool :=
  decide (f.run f.start (Origin.prior z)=End.done)

inductive Valid (p : CTS.Program) (w : Word) (n : Nat) : Nat → Prop where
  | first {a : Credit} (h : Live p w n a) (l : n<w.length) :
      Valid p w n (credit p n a)
  | later (l : w.length≤n) : Valid p w n (cursor p (actual p w n))

variable {p : CTS.Program} {w u v : Word} {n z : Nat} {a : Credit} {f : End.Code}

theorem recover (h : Single.Layout z n u v) : Origin.prior z=u := by
  have b : Origin.Balance u v n z := by
    have e := h.2
    rw [Nat.pow_mul,show (2:Nat)^3=8 by decide] at e
    exact e
  exact (b.full h.1).2

theorem charged (h : Live p w n a) : Valid p w n (credit p n a) := by
  rcases Nat.lt_or_eq_of_le h.1 with l|e
  · exact .first h l
  have y : credit p n a=cursor p (actual p w n) := by
    rw [credit,cursor,←h.2.1]
    change a.base/(Queue.panel p).P+2^(3*n)*a.extension=
      (a.base+(Queue.panel p).P*(2^(3*w.length)*a.extension))/(Queue.panel p).P
    rw [e,Nat.add_mul_div_left _ _ (show 0<(Queue.panel p).P from (Queue.panel p).e.positive _)]
  rw [y]
  exact .later (Nat.le_of_eq e.symm)

theorem initial (p : CTS.Program) (w : Word) : Valid p w 0 0 :=
  by simpa [credit] using charged (Retry.Sparse.start p w)

theorem Valid.count (h : Valid p w n z) : Single.address z=n := by
  cases h with
  | first u _ => exact Single.early_address u
  | later l => exact Single.late_address p w n l

theorem Valid.initial (h : Valid p w n z) : Origin.prior z=w.take n := by
  cases h with
  | first u _ => exact recover (Single.layout_early u)
  | later l => rw [List.take_of_length_le l];exact recover (Single.layout_late p w n l)

theorem Valid.boundary (h : Valid p w n z) (b : f.accept w) :
    complete f z=true ↔ w.length≤n := by
  rw [complete,decide_eq_true_eq,h.initial]
  constructor
  · intro g
    have e := f.unique g b (List.take_prefix n w)
    have l := congrArg List.length e
    rw [List.length_take] at l
    omega
  intro l
  rw [List.take_of_length_le l]
  exact b

theorem Valid.current (h : Valid p w n z) (l : w.length≤n) :
    z=cursor p (actual p w n) ∧ z/2^(3*n)=Queue.body (Retry.tape p w n) := by
  cases h with
  | first _ r => omega
  | later d => exact ⟨rfl,(Single.parts (Single.layout_late p w n d)).1⟩

end Rule30.DoubleRelay.Bobbin.Track.Solo
