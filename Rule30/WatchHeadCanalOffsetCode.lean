import Rule30.WatchHeadCanalOffsetRhythm

/-! Fixed tails for the whole flagged family. The marked clock
and dormant controls use a single canonical installation. Only
the new launch increment advances that row. -/
namespace Rule30.SparseTag.Square.Offset
open Rotor.Front.Pair.Compass.Queue.Flare
open Column.Heartbeat (lost breaks)
open Pivot (domain inferN)
open Tide.Beat (encode)
set_option maxRecDepth 4500

def boundary (n : Nat) := Pivot.boundary n+↑(time n)
def span (n : Nat) := (boundary n-site 0).toNat
def install (n : Nat) (v : Bits) := physical n (flags n v) (clear n v)
def code := Tide.Beat.stack (fun L => span (inferN L)) (fun L => install (inferN L))

private theorem assemble (B : Int) (f : Bits → Row) (w : Bits) (x : Row) (e : f w=x)
    (l : Base x (site 0) 47) (r : ∀i≥B,x i=false) :
    (encode (B-site 0).toNat f).row w=x := by
  funext i
  rw [Encoding.row]
  dsimp only [encode]
  rw [e]
  split
  · rename_i h
    rw [l _ h]
    simp only [Rounds.left,Period.read,List.get_eq_getElem,List.getElem_ofFn,List.length_ofFn]
    exact Rotor.Front.Pair.Compass.Queue.Flare.same (by omega)
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    rw [show site 0+↑(i-site 0).toNat=i by omega]
  rename_i h
  rw [List.length_ofFn] at h
  rw [r _ (by omega)]
  simp [Period.read]

private theorem embedded (L : Nat → Nat) (f : Nat → Bits → Row) (w : Bits) :
    (Tide.Beat.stack L f).row w=(encode (L w.length) (f w.length)).row w := rfl

private theorem blank {x : Row} {b : Int} (p : ∀i≥b,x i=false) (t : Nat) :
    ∀i≥b+↑t,run x t i=false := by
  induction t with
  | zero => exact fun i h => p i (by omega)
  | succ t ih =>
    intro i h
    rw [run,step,ih _ (by omega),ih _ (by omega),ih _ (by omega)]
    rfl

variable (n : Nat) (xs w : Bits) (a : xs.length=armSize n) (p : domain n w)
include a p

theorem installed : code.row (put n xs w)=physical n xs w := by
  obtain ⟨l,u,e⟩ := recover n xs w a p
  rw [code,embedded,Pivot.recovery n l]
  refine assemble (boundary n) (install n) _ _ ?_ (armed n xs w a).1 ?_
  · rw [install,u,e]
  intro i h
  have := prior n xs a
  exact blank (Pivot.blank n w) (elapsed n xs) i (by unfold boundary at h;omega)

theorem initialized :
    (Tide.Beat.simulation Prefix.alarm).Rel (CTS.initial program (put n xs w))
      (code.row (put n xs w)) := by
  rw [installed n xs w a p,←actual n xs w]
  exact (trace n xs w a p).initial

theorem response :
    let x := code.row (put n xs w)
    ((∃t,lost x t) ↔ Reaches (CTS.initial program (put n xs w))) ∧
    ((∃t,lost x t) ↔ Prefix.alarm.eventually x) ∧
    (∀t,breaks x t ↔ w=intact n ∧ t=stamp n xs) ∧
    ∀t,breaks x t → decode n t=xs := by
  rw [installed n xs w a p]
  dsimp only
  rw [loss n xs w a p,spatial n xs w a p,source n xs w a p]
  exact ⟨Iff.rfl,Iff.rfl,fun t => (exactBreak n xs w a p t).trans and_comm,
    recoverBreak n xs w a p⟩

end Rule30.SparseTag.Square.Offset
