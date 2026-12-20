import Rule30.GridRevisitPhaseDelayChargeInput

/-!
Addresses and dates when a sampled cell is assigned a trial value
after an arbitrary instruction prefix. All source instructions and
table entries remain installed on both branches.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Delay.Charge
open HiddenFollow.Phase hiding total
open Tally (Job total contact result ending init site)
open HiddenTile.Fir (view view_run)
open HiddenTile.Relay (put)
open Unary (Program Ahead)
open Ruler (frame)
open Bridge (Arrival)

def suffix (u v : List Job) := core v++balance (u++v).length
def date (e : Bool) (u : List Job) := Tally.time e (core u)
def position (e : Bool) (u v : List Job) := site e (core u)-anchor (u++v).length
def target (e d : Bool) (u v : List Job) :=
  ((17:Int)+317*↑(u++v).length-total e u-total d v).toNat

theorem split (u v : List Job) : code (u++v)=core u++suffix u v := by
  rw [code,core,List.flatMap_append,List.append_assoc]
  rfl

theorem tally (e d : Bool) (u v : List Job) :
    total e (core u)+total d (suffix u v)=73*(total e u+total d v)+9*↑(u++v).length := by
  rw [suffix,(combine _ _ _).1,(bias _ _).2,(widen_all _ _).2.1,(widen_all _ _).2.1]
  omega

theorem split_size (u v : List Job) :
    (core u).length+(suffix u v).length=85*(u++v).length := by
  rw [←List.length_append,←split,(counts false _).1]

theorem split_key (e d : Bool) (u v : List Job) :
    0<target e d u v ∧
    ↑(target e d u v)+total e u+total d v=(17:Int)+317*↑(u++v).length := by
  have l := Tally.bound e u
  have r := Tally.bound d v
  unfold target
  rw [List.length_append]
  omega

theorem times (e d : Bool) (u v : List Job) :
    date e u+ending d (suffix u v)+elapsed State.low rail=2482*target e d u v := by
  have p := (Tally.clock e (core u)).1
  have q := (Tally.clock d (suffix u v)).2
  have s := split_size u v
  have b := Tally.bound d (suffix u v)
  have h := tally e d u v
  have t := strand.2.2.2
  have m := (split_key e d u v).2
  unfold date ending
  omega

theorem limit (e : Bool) (u v : List Job) :
    date e u≤contact e (code (u++v)) := by
  have q := (Tally.clock e (core u)).1
  have t := (Tally.clock e (code (u++v))).2
  have b := Tally.bound (result e (core u)) (suffix u v)
  rw [split,List.length_append,(combine _ _ _).1] at t
  unfold date
  rw [split]
  omega

theorem position_bound (e : Bool) (u v : List Job) :
    49113+↑(date e u)<position e u v := by
  have t := (widen_all e u).1
  unfold position date site anchor Tally.ray
  rw [List.length_append,t]
  omega

theorem current (a b c : Bool) (u v : List Job) (w : Program) :
    let e := init a b c
    let x := system a b c (u++v) w
    run x (date e u) (position e u v)=result e u := by
  have h := (Tally.orbit (prep w (u++v).length) a b c (core u) (suffix u v)).2.2
  rw [←split,(widen_all _ _).2.2] at h
  dsimp only
  rw [system,view_run,view,position,show anchor (u++v).length+
    (site (init a b c) (core u)-anchor (u++v).length)=site (init a b c) (core u) by omega]
  exact h

def turn (a b c : Bool) (u v : List Job) (w : Program) (d : Bool) :=
  put (run (system a b c (u++v) w) (date (init a b c) u)) (position (init a b c) u v) d

def moving (a b c : Bool) (u v : List Job) (w : Program) (d : Bool) :=
  view (turn a b c u v w d) (date (init a b c) u)

theorem unedited (a b c : Bool) (u v : List Job) (w : Program) (d : Bool)
    (i : Int) (l : i<49113) :
    moving a b c u v w d i=frame (system a b c (u++v) w) (date (init a b c) u) i := by
  have t := position_bound (init a b c) u v
  rw [moving,view,turn,put,if_neg (by omega),frame,Int.add_comm]

theorem rebase (a b c : Bool) (u v : List Job) (w : Program) (d : Bool) :
    let e := init a b c
    let t := date e u
    moving a b c u v w d=view
      (put (run (source a b c (u++v) w) t) (site e (core u)) d) (anchor (u++v).length+↑t) := by
  funext i
  dsimp only
  rw [moving,view,turn,system,view_run,view,put,put,view,position,Int.add_assoc]
  congr 1
  exact propext (by omega)

end Rule30.Grid.Revisit.PhaseCounter.Delay.Charge
