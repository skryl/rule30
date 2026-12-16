import Rule30.DoubleRelayBobbinTrackLocatorEvent

/-! The two-column recording may start at any ordinary tick. On the fixed interpreter the test reports unboundedly often exactly for a halting source. Earlier provisional outputs need not be correct. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Locator
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open Center (Edge)
open Origin (core place Stream record back)
set_option Elab.async false

/-- Observers attach once, at an arbitrary ordinary tick. Each new
sample extends the same prefix by one more pair of station readings. -/
def repeating (p : CTS.Program) (x : Row) :=
  ∀k,∃B,k≤B ∧ alarm p (Origin.clip x (B+1))=true

variable {p : CTS.Program} {w : Word}

theorem repeats (q : p.size=8) (s : Nat) :
    repeating p (run ((Queue.code p).row w) s) ↔
    ∀k,∃t,k≤t ∧ present p w t := by
  constructor
  · intro h k
    obtain ⟨B,l,f⟩ := h (westSpan p w s+k)
    exact ⟨_,show k≤s+B by omega,confident (s:=s) (w:=w) (B:=B) q (by omega) f⟩
  intro h k
  obtain ⟨t,l,a⟩ := h (s+budget (westSpan p w s)+k)
  refine ⟨t-s,by omega,(actual (s:=s) (w:=w) (B:=t-s) q (by omega)).mpr ?_⟩
  rwa [Nat.add_sub_of_le (show s≤t by omega)]

theorem late {P v : Word} {H : Prop} (e : Latch.Emitter P v H) (s : Nat) :
    repeating (Latch.table P) (run (Contact.row (Latch.machine P) v) s) ↔ H := by
  change repeating (Latch.table P) (run ((Queue.code (Latch.table P)).row (Weave.input v)) s) ↔ H
  rw [repeats (p:=Latch.table P) (w:=Weave.input v) (by rfl)]
  constructor
  · intro h
    obtain ⟨t,_,n,z⟩ := h 0
    exact e.moving.mp ⟨n,t,z⟩
  intro h k
  obtain ⟨n,t,a,b,g⟩ := (e.repeated k).mpr h
  exact ⟨t,Nat.le_trans a b,n,g⟩

namespace Fixed
open Latch.Script (program board)
variable {n : Nat} (q : Bobbin.Script.Table n) (c : Bobbin.Script.State n)

theorem machine (s : Nat) :
    repeating program (run (board q c) s) ↔ Halts (Two.step q) (Two.stopped q) c :=
  late (Latch.Script.correct q c) s

theorem no_more (s : Nat) (h : ¬Halts (Two.step q) (Two.stopped q) c)
    (B : Nat) (l : westSpan program (Latch.Script.tape q c) s≤B) :
    alarm program (Origin.clip (run (board q c) s) (B+1))=false := by
  apply Bool.eq_false_iff.mpr
  intro g
  obtain ⟨j,z⟩ := confident Latch.Script.eight l g
  exact h ((Latch.Script.moving q c).mp ⟨j,s+B,z⟩)

end Fixed

end Rule30.DoubleRelay.Bobbin.Track.Locator
