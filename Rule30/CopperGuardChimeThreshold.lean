import Rule30.CopperGuardChimeCompare

/-!
Any family already known to halt on an upper interval of first
counter values admits a clock readout for this order predicate.
The installation receives the cutoff value, not the result.
-/
namespace Rule30.Copper.GuardChime
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue.Fast (Clock raw)
open Queue.Binary (age body)
open Queue.Flare (Base gate terminal Socket same inspect)
open Queue.Flare.Mill (slide slideRun)
open CTS (Program)
open Ruler (frame)
set_option maxRecDepth 8192
set_option Elab.async false
open Queue.Flare.Focus.Path (state live)
open Queue.Binary (elapsed Loaded Move parse)
open Queue.Flare.Focus (train)
open DoubleRelay.Bobbin

open Track.Fixed (source input)

def Reports (x : Row) (v : Nat) := ∃t, v≤t ∧ heard x t

variable {m : Nat} (q : Fin m → Two.Instr (Fin m)) (i : Fin m) (x y b : Nat)

def test := board source (input q ⟨i,x,y⟩) (order q i y b)

theorem threshold (v : Nat) : Reports (test q i x y b).row v ↔ b<x :=
  (stationTest source _ _ v).trans (ordered q i y b x)

theorem detects (v : Nat)
    (h : ∀ z, Halts (Two.step q) (Two.stopped q) ⟨i,z,y⟩ ↔ b<z) :
    Reports (test q i x y b).row v ↔
      Halts CTS.next CTS.halted (CTS.initial source (input q ⟨i,x,y⟩)) :=
  (threshold q i x y b v).trans ((h x).symm.trans (Track.Fixed.correct q _).symm)

def tape (a z : Nat) := input compare (start a z)
def reference (z : Nat) := order compare 0 z z
def sample (a z : Nat) := (test compare 0 a z z).row

theorem exact (v : Nat) : Reports (sample x y) v ↔ y<x :=
  threshold compare 0 x y y v

theorem source_test (v : Nat) :
    Reports (sample x y) v ↔ Halts (Two.step compare) (Two.stopped compare) (start x y) :=
  (exact _ _ _).trans (outcome _ _).symm

theorem track_test (v : Nat) :
    Reports (sample x y) v ↔ Halts CTS.next CTS.halted (CTS.initial source (tape x y)) :=
  detects compare 0 x y y v (fun z => outcome z y)

theorem after_each (n : Nat) (h : y<x) :
    ∃t, tick source (tape x y) n≤t ∧ heard (sample x y) t :=
  (exact _ _ _).mpr h

theorem silent_branch (l : x≤y) : ∀ t, ¬heard (sample x y) t :=
  fun t e => Nat.not_lt.mpr l ((exact x y 0).mp ⟨t,Nat.zero_le _,e⟩)

end Rule30.Copper.GuardChime
