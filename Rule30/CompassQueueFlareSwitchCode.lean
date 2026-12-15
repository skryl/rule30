import Rule30.CompassQueueFlareSwitchSource

/-! One fixed-exterior encoding. The small Queue uses its first
command time directly. Both longer tapes have an equally long
prepared prefix, followed by a six-tick test of tap four. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Switch
open Pulse (Word)
open Relay (tape after wire)

def index (t : Nat) := if t=0 then 68 else 14+8*t
def delay (t : Nat) := if t=0 then 98 else 6
def stop (t : Nat) := top (delay t) (index t)+12
def size (t : Nat) := (stop t-↑t-site 0+1).toNat
def install (t : Nat) (w : Word) :=
  Back.prepare (board (delay t) (index t) w) (stop t) t
def copy (w : Word) := if w.length≤1 then w else wire w

def code : Encoding where
  left := Rounds.left
  right := Watched.code.right
  start _ := site 0
  data w := List.ofFn fun i : Fin (size (w.length-1)) =>
    install (w.length-1) (copy w) (site 0+↑i.val)

theorem endPoint (t : Nat) (w : Word) :
    run (install t w) t=board (delay t) (index t) w :=
  (Back.earlier (blank _ _ _) t).1

theorem key (t : Nat) (w : Word) :
    Key.Open (run (install t w) (t+delay t)) (index t) false := by
  rw [run_add,endPoint]
  exact opening ..

theorem wall (t : Nat) (w : Word) : Base (install t w) (site 0) 47 := by
  apply Key.exterior (key t w)
  · unfold index delay Key.address gate
    split <;> omega
  unfold index delay
  split <;> omega

theorem encoded (w : Word) : code.row w=install (w.length-1) (copy w) := by
  funext i
  rw [Encoding.row]
  dsimp only [code]
  split
  · rename_i h
    rw [wall _ _ i h]
    simp only [Rounds.left,Period.read,List.get_eq_getElem,List.getElem_ofFn,List.length_ofFn]
    exact Flare.same (by omega)
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    rw [show site 0+↑(i-site 0).toNat=i by omega]
  rename_i h
  rw [List.length_ofFn] at h
  have e : i>stop (w.length-1)-↑(w.length-1:Nat) := by unfold size at h;omega
  rw [install,stop,(Back.earlier (blank _ _ _) (w.length-1)).2 _ e]
  simp [Watched.code,Period.read]

theorem begins (w : Word) : Key.begins (code.row w) := by
  rw [encoded]
  exact Key.starting (wall _ _)

theorem direct (w : Word) (g : w.length≤1) : code.row w=board 98 68 w := by
  rw [encoded,show w.length-1=0 by omega,copy,if_pos g]
  rfl

theorem cropped (w : Word) : upper (w.take 3)=upper w := by
  rw [upper,upper,←Relay.residue,Nat.mod_mod_of_dvd _ (by decide : 32∣512)]

theorem placed (m : Nat) (b : Bool) : code.row (tape m b)=install (depth m) (after m b) := by
  rw [encoded,copy,Relay.length,if_neg (by unfold Relay.depth;omega),Nat.add_sub_cancel,Relay.wired]
  unfold install board dataRow
  rw [cropped]

theorem long (m : Nat) : delay (depth m)=6 ∧ index (depth m)=14+8*depth m := by
  unfold delay index depth Relay.depth
  split <;> first | omega | exact ⟨rfl,rfl⟩

theorem row (m : Nat) (b : Bool) :
    run (code.row (tape m b)) (depth m)=board 6 (index (depth m)) (after m b) := by
  rw [placed,endPoint,(long m).1]

theorem arrival (m : Nat) (b : Bool) :
    Key.Open (run (code.row (tape m b)) (depth m+6)) (index (depth m)) false := by
  rw [run_add,row]
  exact opening ..

theorem prior (m : Nat) (b : Bool) (u : Nat) (l : u≤depth m+6) :
    ¬Prefix.alarm.fires (run (code.row (tape m b)) u) ∧
    (Key.event (run (code.row (tape m b)) u) ↔ u=depth m+6) := by
  rw [Prefix.fires]
  exact Key.clear (begins _) (arrival ..) l

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Switch
