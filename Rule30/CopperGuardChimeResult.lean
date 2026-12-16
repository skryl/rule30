import Rule30.CopperGuardChimeWindow
import Rule30.DoubleRelayBobbinTrackFixedEscape
/-!
One finite-patch encoding for all pairs of natural numbers.
Physical order testing is simultaneous with the moving run. The
threshold is determined by the second counter at installation,
so the first stationary alarm need not follow the actual halt.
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

open Track.Fixed (source)
open Queue.Fast (shape)

def pairCode (x y : Nat) := List.replicate x true ++ List.replicate y false
def setup (w : Word) := test compare 0 (w.count true) (w.count false) (w.count false)
def encoding := encode setup

variable (x y : Nat)

def row := encoding.row (pairCode x y)
def atTime (k : Nat) := tick source (tape x y) k
def observation (k : Nat) := field source (reference y) (atTime x y k) (row x y)
def active (k : Nat) := live source (tape x y) k
def queue (k : Nat) := state source (tape x y) k
def reader := current source (tape x y)

theorem loaded_row : row x y=sample x y := by
  rw [row,encoding,encoded]
  simp [setup,pairCode,sample,List.count_append,List.count_replicate]

theorem ongoing {k : Nat} (a : active x y k) (j : Nat) (v : Word) :
    parse (reader x y) (raw source).length (observation x y k) j v=true ↔
      k=j ∧ v=(queue x y k).tape := by
  rw [observation,loaded_row]
  exact unique source _ (reference y) a _ _

theorem advance {k : Nat} (a : active x y (k+1)) :
    ∃d, 0<d ∧ (∀n, Move (reader x y) (shape source) (observation x y k) n ↔ n=d) ∧
      atTime x y (k+1)=atTime x y k+scale source*d := by
  rw [observation,loaded_row]
  exact command source _ (reference y) a

theorem result (v : Nat) :
    (∃t,flag (readRow (run (run (row x y) v) t))=true) ↔
      Halts (Two.step compare) (Two.stopped compare) (start x y) := by
  rw [suffix,loaded_row]
  exact source_test x y v

theorem precise (v : Nat) :
    (∃t,flag (readRow (run (run (row x y) v) t))=true) ↔
      Halts CTS.next CTS.halted (CTS.initial source (tape x y)) := by
  rw [suffix,loaded_row]
  exact track_test x y v

theorem escaping (e : x≤y) :
    (∀t,flag (readRow (run (row x y) t))=false) ∧
    (∀k, active x y k) ∧ (∀ b,∃j,∀k≥j, b<(queue x y k).tape.length) := by
  have h := mt (outcome x y).mp (Nat.not_lt.mpr e)
  refine ⟨?_,?_,(Track.Fixed.escapes compare (start x y)).mpr h⟩
  · intro t
    rw [loaded_row,←Bool.not_eq_true,crop]
    exact silent_branch x y e t
  intro k j _ l
  exact h ((Track.Fixed.correct compare (start x y)).mp ⟨j,l⟩)

theorem after_empty {k : Nat} (h : CTS.halted (queue x y k)) :
    ∃t,flag (readRow (run (run (row x y) (atTime x y k)) t))=true :=
  (precise _ _ _).mpr ⟨k,h⟩

end Rule30.Copper.GuardChime
