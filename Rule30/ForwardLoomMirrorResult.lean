import Rule30.ForwardLoomMirrorMatrix
import Rule30.ForwardLoomMirrorVeto
import Rule30.ForwardLoomMirrorLiteral

/-! All finite tapes of the sparse table, and a direct installation
on equal-length literal fields without the preliminary sign routing.
The source equivalence is a reduction. The Queue jobs in the orbit
are independent copies of the two-command singleton program. -/
namespace Rule30.ForwardLoom.Mirror
open HiddenTile
open SparseTag (Bits Reaches)
open Rotor.Front.Pair.Compass.Ring.Peak.Color (regular)

def code := encode tasks List.length
def direct (n : Nat) (u v : Bits) := board n (masks u v)

theorem row (w : Bits) : code.row w=board w.length (tasks w) :=
  installed _ _ _ (all w).2.1

theorem geometry (w : Bits) :
    (code.data w).length=size w.length (space w.length) := by
  simp [code,encode,(all w).1]

theorem source (w : Bits) :
    (high (tasks w)=true ↔ Reaches (CTS.initial SparseTag.program w)) := by
  rw [high,decide_eq_true_eq]
  exact (all w).2.2

theorem clocked (w : Bits) :
    Report (run (code.row w)) (atTime w.length (space w.length)) (high (tasks w)) := by
  rw [row,←(all w).1]
  exact signal w.length (all w).2.1

theorem heard (w : Bits) :
    Elm.alarm (run (code.row w)) ↔ Reaches (CTS.initial SparseTag.program w) :=
  (clocked w).1.1.trans (source w)

theorem detected (w : Bits) :
    Elm.detector.eventually (code.row w) ↔ Reaches (CTS.initial SparseTag.program w) :=
  (clocked w).1.2.1.trans (source w)

theorem marked (w : Bits) (k : Nat) (l : k≤w.length) :
    Cedar.occupied (rack w.length (tasks w) k) ↔ Reaches (CTS.initial SparseTag.program w) :=
  (relay (all w).2.1 l).2.trans (source w)

theorem nonregular : ¬regular (fun w => Elm.alarm (run (code.row w))) :=
  SparseTag.nonregular (fun _ _ => heard _)

theorem word_nonregular : ¬regular (fun w => Elm.detector.eventually (code.row w)) :=
  SparseTag.nonregular (fun _ _ => detected _)

theorem pin (u v : Bits) (h : u.length=v.length) :
    high (masks u v)=true ↔ Reaches (CTS.initial SparseTag.program (SparseTag.pair u v)) := by
  rw [high,decide_eq_true_eq]
  exact (two u v h).2.2

theorem report_direct (n : Nat) (u v : Bits) (h : u.length=v.length) :
    Report (run (direct n u v)) (atTime n ((2*u.length)*(2*u.length))) (high (masks u v)) := by
  rw [←(two u v h).1]
  exact signal n (two u v h).2.1

theorem check (n : Nat) (u v : Bits) (h : u.length=v.length) :
    Elm.alarm (run (direct n u v)) ↔ Reaches (CTS.initial SparseTag.program (SparseTag.pair u v)) :=
  (report_direct n u v h).1.1.trans (pin u v h)

theorem decision (n : Nat) (u v : Bits) (h : u.length=v.length) :
    Elm.detector.eventually (direct n u v) ↔ u.count true≠v.count true :=
  (report_direct n u v h).1.2.1.trans ((pin u v h).trans (SparseTag.weights u v))

theorem carries (n k : Nat) (l : k≤n) (u v : Bits) (h : u.length=v.length) :
    Cedar.occupied (rack n (masks u v) k) ↔ Elm.alarm (run (direct n u v)) :=
  (result (two u v h).2.1 l).2.symm

theorem necessary (n k : Nat) (l : k≤n) (u v : Bits) (h : u.length=v.length)
    (e : Reaches (CTS.initial SparseTag.program (SparseTag.pair u v))) :
    Report (Alder.change (direct n u v) (cutoff ((masks u v).length)+(Ash.period*k+8740))
      (-loc n (masks u v).length-7865)) (atTime n (masks u v).length) false :=
  generated (two u v h).2.1 l ((carries n k l u v h).mpr ((check n u v h).mpr e))

end Rule30.ForwardLoom.Mirror
