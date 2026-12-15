import Rule30.CompassQueueFlareWait
import Rule30.CompassQueueFlareEdit

/-! Prepend arbitrarily many zero commands to either one-symbol
Queue. Each extra zero adds one inverse tick to the finite patch.
Only the tape length sets the preparation depth. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Prefix
open Pulse (Word)
open Back (ahead)
open CTS (initial next)

def tape (k : Nat) (v : Bool) : Word := List.replicate k false ++ [v]
def row (t : Nat) (w : Word) :=
  Back.prepare (Copy.board (8*t) w) (ahead t+34) t

def size (t : Nat) := 35+103*t

theorem endPoint (t : Nat) (w : Word) :
    run (row t w) t=Copy.board (8*t) w :=
  (Back.earlier (Copy.blank (8*t) w) t).1

theorem blank (t : Nat) (w : Word) (i : Int) (h : site 0+↑(size t)≤i) :
    row t w i=false :=
  (Back.earlier (Copy.blank (8*t) w) t).2 i (by unfold size site at *;omega)

theorem armed (t : Nat) (w : Word) : Armed (row t w) (site 0) :=
  Back.armed (t:=t) (Copy.ready _ w) (Copy.blank _ w)

theorem quiet (t : Nat) (w : Word) (u : Nat) (h : u<t) : ¬lit (run (row t w) u) :=
  Back.quiet (t:=t) (Copy.ready _ w).1 (Copy.blank _ w) u h

theorem eventual (t : Nat) (w : Word) : rings (row t w) ↔ rings (Copy.board (8*t) w) :=
  Back.eventual (t:=t) (Copy.ready _ w).1 (Copy.blank _ w)

theorem firstHit (t : Nat) : first (row t [true]) (1602+209*t) := by
  rw [show 1602+209*t=t+(1602+26*(8*t)) by omega]
  exact Back.shifted (t:=t) (Copy.ready _ _).1 (Copy.blank _ _) (Copy.sent _)

theorem firstContact (t : Nat) : firstLow (row t [true]) (site 0) (143+19*t) := by
  obtain ⟨j,h,e⟩ := ((armed t [true]).time _).mp (firstHit t)
  rw [show 143+19*t=j by unfold flightTime at e;omega]
  exact h

theorem silent (t : Nat) : ¬rings (row t [false]) ∧ ∀ j,¬low (row t [false]) (site 0) j := by
  have b : ¬rings (row t [false]) := mt (eventual t _).mp (Copy.zero _)
  exact ⟨b,fun j h => b ((armed t _).heard.mpr ⟨j,h⟩)⟩

def depth (w : Word) := w.length-1
def seed (w : Word) := row (depth w) (w.drop (depth w))

def code : Encoding where
  left := Rounds.left
  right := Watched.code.right
  start _ := site 0
  data w := List.ofFn fun i : Fin (size (depth w)) => seed w (site 0+↑i.val)

theorem encoded (w : Word) : code.row w=seed w := by
  funext i
  rw [Encoding.row]
  dsimp only [code]
  split
  · rename_i h
    rw [seed,(armed ..).1 i h]
    simp only [Rounds.left,Period.read,List.get_eq_getElem,List.getElem_ofFn,List.length_ofFn]
    exact same (by omega)
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    rw [show site 0+↑(i-site 0).toNat=i by omega]
  rename_i h
  rw [List.length_ofFn] at h
  rw [seed,blank _ _ _ (by omega)]
  simp [Watched.code,Period.read]

theorem placed (t : Nat) (v : Bool) : code.row (tape t v)=row t [v] := by
  rw [encoded,seed,tape,depth]
  simp

theorem empty : ¬rings (code.row []) := by
  rw [encoded]
  exact Copy.empty 0

theorem wrote (t : Nat) :
    let x := code.row (tape t true)
    run x (t+195) (223+104*↑t-1)=true ∧ run x (t+196) (223+104*↑t)=false := by
  dsimp only
  rw [placed,run_add,run_add,endPoint]
  rw [show 223+104*↑t-1=site (8*t)+213 by unfold site;omega,
    show 223+104*↑t=site (8*t)+214 by unfold site;omega]
  exact Copy.wrote _

theorem changed (t : Nat) :
    let y := run (code.row (tape t true)) (t+196)
    first y (1406+208*t) ∧ first (Copy.flip y (223+104*↑t)) (3133+208*t) := by
  dsimp only
  rw [placed,run_add,endPoint,show 223+104*↑t=site (8*t)+214 by unfold site;omega,
    show 208*t=26*(8*t) by omega]
  exact Copy.difference _

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Prefix
