import Rule30.DoubleRelayBobbinTrackLocator
import Rule30.DoubleRelayBobbinTrackRetrySparseRun

/-! Use direct column measurements of generated heads in place of external cyclic tag execution. The physically read clock determines the exact current tape at a candidate tick. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Witness
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open Queue.Diagonal (Column column)
open Locator (present rank)
open Locator.Probe (field guess due passes)
set_option Elab.async false

/-- At a prospective tick the only two state variables updated by
the generated-head reader are a nominal clock and a tail position.
The decoded source state is never passed to the algorithm. -/
def test (p : CTS.Program) (g : Nat) (C : Column) (u : Word) (t : Nat) :=
  let n := rank p t
  decide (n%8=0) &&
    decide (Queue.stamp p u+t=Origin.age p Origin.singleton n) &&
    decide ((Retry.Sparse.cursor p g u.length C n).nominal=t)

variable {p : CTS.Program} {g t n : Nat} {w u v : Word} {C D : Column}

theorem age_inj (h : Origin.age p u n=Origin.age p v n) : u=v := by
  rw [Origin.age,Origin.age] at h
  have a := Nat.eq_of_mul_eq_mul_left (show 0<(Queue.panel p).P from (Queue.panel p).e.positive _)
    (Nat.add_right_cancel h)
  have z := Nat.eq_of_mul_eq_mul_left (show 0<8^n from Nat.pow_pos (by decide)) a
  rw [←Span.Binary.restored u,Nat.add_right_cancel z,Span.Binary.restored]

theorem at_time (h : Queue.stamp p w+t=Origin.age p u n) :
    Retry.elapsed p w n=t ↔ Retry.tape p w n=u := by
  have g : Origin.Appears p w (Retry.tape p w n) n (Retry.elapsed p w n) :=
    Origin.appears_iff.mpr (Retry.arrival ..)
  have z := Origin.date_iff.mp g
  constructor
  · intro e
    rw [e,h] at z
    exact age_inj z.symm
  intro e
  rw [e,←h] at z
  exact Nat.add_left_cancel z

theorem clocked (p : CTS.Program) (g : Nat) (w : Word) (n : Nat) :
    (Retry.Sparse.cursor p g w.length (column (field p g w)) n).nominal=Retry.elapsed p w n :=
  congrArg Retry.Reader.Cursor.nominal (Retry.Sparse.cursor_at p g w n)

theorem equivalent :
    test p g (column (field p g w)) w t=Locator.verify p w t := by
  apply Bool.eq_iff_iff.mpr
  simp only [test,Locator.verify,Bool.and_eq_true,decide_eq_true_eq,clocked]
  exact and_congr_right (fun h => at_time h.2)

theorem sparse (h : Retry.Sparse.Agrees p g C D (rank p t)) :
    test p g C w t=test p g D w t := by
  simp only [test,Retry.Sparse.cursor_sparse p g w.length C h]

end Rule30.DoubleRelay.Bobbin.Track.Witness
