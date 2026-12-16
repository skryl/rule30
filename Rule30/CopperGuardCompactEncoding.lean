import Rule30.CopperGuardCompactDock

import Rule30.CopperGuardForkEncoding

/-!
A generic installation for a panel with a fixed roof and date.
The loader remains a function of the raw input. The wall and
zero background are independent of all panel parameters.
-/
namespace Rule30.Copper.GuardCompact
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Watched.Control (Pair push)

open Rotor.Front.Pair.Compass
open Pulse (Word)
open CopperGuard.Two (hitAt)
open Repetition (Failed)

structure Lodge where
  time : Nat
  port : Int
  roof : Int
  load : Word → Row
  panel : ∀ v, Coupler.Panel (run (load v) time) port
  clear : ∀ v, ∀ i≥roof, load v i=false

variable (q : Lodge)
def station := site q.port q.time
def origin : Int := 41*↑(links q.time)+31
def base := 4+links q.time-cost q.time
def spare := 13-base q%13
def floor : Int := -41*↑(spare q)
def patchSize := (q.roof-station q-floor q-1).toNat
def start (w : Word) := Copper.place (q.load w) (station q)
def encoding : Encoding where
  left := wall
  right := ⟨[false],by decide⟩
  start _ := floor q+1
  data w := List.ofFn fun i : Fin (patchSize q) => start q w (floor q+1+↑i.val)

theorem position : station q+origin q=q.port+31 := by unfold station site origin;omega

variable (w : Word)

theorem lower : Lower (q.load w) (station q) (base q) := by
  intro i
  have g := west (q.panel w).1 0 (Nat.zero_le _) (station q-↑i)
    (by unfold station;omega)
  rw [run,Nat.sub_zero,show (site q.port q.time-(station q-↑i)).toNat=i
    by unfold station;omega] at g
  exact g

theorem left : Lower (start q w) (floor q) 0 := by
  have f := (Coupler.downstream (lower q w) (spare q)).phase
    (u:=0) (by unfold spare;omega)
  intro i
  rw [start,Copper.place,show station q+(floor q-↑i)=station q-41*↑(spare q)-↑i
    by unfold floor;omega,f]

theorem right (i : Int) (h : q.roof-station q≤i) :
    start q w i=false := q.clear _ _ (by omega)

theorem geometry : (encoding q).start w=floor q+1 ∧
    -532≤floor q+1 ∧ floor q+1≤ -40 ∧ ((encoding q).data w).length=patchSize q := by
  refine ⟨rfl,?_,?_,List.length_ofFn⟩ <;> unfold floor spare <;> omega

theorem installed : (encoding q).row w=start q w := by
  funext i
  rw [Encoding.row]
  dsimp only [encoding]
  by_cases h : i≤floor q
  · rw [if_pos (by omega),wall_read]
    have z := left q w (floor q+1-i-1).toNat
    rw [show floor q-↑(floor q+1-i-1).toNat=i by omega] at z
    exact z.symm
  rw [if_neg (by omega)]
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn,
      show floor q+1+↑(i-(floor q+1)).toNat=i by omega]
  rename_i a
  simp only [List.length_ofFn,patchSize] at a
  rw [right _ _ _ (by omega)]
  simp [Period.read]

theorem physical (t : Nat) (i : Int) :
    Ruler.frame ((encoding q).row w) t (i-station q)=Ruler.frame (q.load w) t i := by
  rw [installed,Ruler.frame,Ruler.frame,start,Copper.translate]
  congr 1;omega

theorem capture : run ((encoding q).row w) q.time (origin q)=
    run (q.load w) q.time (q.port+31) := by
  rw [installed,start,Copper.translate,position]

theorem report (e : run (q.load w) q.time (q.port+31)=false) :
    Watched.Control.First ((encoding q).row w) (due q.time) := by
  have g := (heard (q.panel w) e).1
  rw [installed]
  exact ⟨(hitAt ..).mpr g.1,fun i l a => g.2 i l ((hitAt ..).mp a)⟩

theorem quiet (e : run (q.load w) q.time (q.port+31)=true) (t : Nat) :
    ¬Watched.alarm.fires (run ((encoding q).row w) t) := by
  rw [installed,start,hitAt]
  exact never (q.panel w) e _

theorem exactAlarm :
    Watched.alarm.eventually ((encoding q).row w) ↔ run (q.load w) q.time (q.port+31)=false := by
  cases h : run (q.load w) q.time (q.port+31)
  · exact iff_of_true ⟨_,(report q w h).1⟩ rfl
  exact iff_of_false (fun ⟨t,a⟩ => quiet _ _ h t a) (by decide)

theorem broken : Failed (run ((encoding q).row w)) 0 ↔
    run (q.load w) q.time (q.port+31)=false := by
  rw [installed,start,Copper.centered]
  exact detects (q.panel w)

end Rule30.Copper.GuardCompact
