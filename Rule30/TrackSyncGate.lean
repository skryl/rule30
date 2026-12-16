import Rule30.TrackSyncEdges

/-! Both alternatives present the same entire western half
at one fixed physical time. A change at that one generated
cell, without changing any other cell, reverses the continuation
at site zero. -/
namespace Rule30.TrackSync
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Queue.Tower.Sentry.Canal
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
open TrackBeacon (Word tip queue)
set_option Elab.async false
set_option maxRecDepth 5500

open Solo.Gate (entry port Ready)

variable {h : Nat} {w : Word} {b : Bool} (n : Nat)

def source (h : Nat) (w : Word) (n : Nat) :=
  Landing.source (prepared h w) (pin h) (due h) n

theorem stage :
    (computer h w n).x=Solo.Gate.stage (due h) n (source h w n) := rfl

theorem Good.signal (g : Good h w b) :
    run (source h w n) (due h) (port (due h) n)=b := by
  have z := g.cell n
  rw [stage] at z
  exact (Solo.Gate.ready _ _ _).cell.symm.trans z

theorem Good.window (g : Good h w b) :
    Ready (run (computer h w n).x (due h)) (port (due h) n) b := by
  rw [stage,←g.signal n]
  exact Solo.Gate.ready ..

theorem westSame (u v : Word) :
    ∀i<port (due h) n,run (computer h u n).x (due h) i=run (computer h v n).x (due h) i := by
  intro i l
  rw [stage,stage,Solo.Gate.restore,Solo.Gate.restore,Solo.Gate.dock,Solo.Gate.dock,if_pos l,if_pos l]

theorem Good.alarm (g : Good h w b) :
    let x := (computer h w n).x
    (Welcome.seen x ↔ Weave.Stops (machine payload).compile (false,w)) ∧
    (Welcome.seen x ↔ Solo.Gate.heard x) ∧
    (b=false → Welcome.Arrival x (Welcome.arrival (due h) n)) ∧
    (b=true → Welcome.quiet x) := by
  dsimp only
  rw [stage]
  have z := Welcome.selected (source h w n) (due h) n
  refine ⟨z.2.2.1.trans ?_,z.2.1,?_,?_⟩
  · rw [g.signal n,g.stops]
  · intro e;exact Welcome.send _ _ _ ((g.signal n).trans e)
  intro e;exact Welcome.control _ _ _ ((g.signal n).trans e)

def replace (x : Row) (t : Nat) (j : Int) (a : Bool) : Row :=
  fun i => if i=j then a else run x t i

def changed (x : Row) (t : Nat) (j : Int) (a : Bool) (s : Nat) :=
  if s<t then run x s else run (replace x t j a) (s-t)

theorem Good.intervention (g : Good h w b) (a : Bool) :
    let y := changed (computer h w n).x (due h) (port (due h) n) a
    Solo.Gate.Verdict (fun s => y s 0) (due h) n a := by
  let t := due h
  let j := port t n
  let x := (computer h w n).x
  let y := changed x t j a
  have r : Ready (run x t) j b := g.window n
  apply Solo.Gate.result (y:=y)
  · change Ready (changed x t j a t) j a
    rw [changed,if_neg (by omega),Nat.sub_self,run]
    refine ⟨?_,?_,?_⟩
    · intro i hi
      rw [replace,if_neg (by omega)]
      exact r.lower i hi
    · intro i hi
      rw [replace,if_neg (by omega)]
      exact r.patch i hi
    rw [replace,if_pos rfl]
  · intro i l
    unfold y changed
    rw [if_pos l]
    exact Solo.Gate.preceding t n (source h w n) i l
  intro i
  unfold y changed
  rw [if_neg (by omega),if_neg (by omega),Nat.add_sub_cancel_left,Nat.sub_self,run]

end Rule30.TrackSync
