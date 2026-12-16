import Rule30.ForwardLoomB75MeterLaunch

namespace Rule30.ForwardLoom.B75.Meter
open Rule30.HiddenTile
open Rule30.HiddenTile.Holly
open Rule30.HiddenTile.Holly.Home.Nine
open Rule30.Recurrent (frame)
open Rule30.HiddenTile.Fir (view)
open Rule30.Routing.Op (LeftEq)
set_option Elab.async false

def guide : List Nat → Row → Row
  | [],y => y
  | k::ks,y => turn (opcode k) (guide ks y)

def middle : List Nat := List.replicate 30 1 ++ [5,4,1]
def block (y : Row) := first (guide middle (last y))

abbrev Slot := Fin 7
def phase (m : Slot) : Phase := [5,7,4,3,1,0,6][m.val]!
def tick (pulse : Bool) (m : Slot) : Slot :=
  if pulse then 1 else ⟨(m.val+1)%7,Nat.mod_lt _ (by decide)⟩

def good (d : Nat) := d%7=0 ∨ d%7=1 ∨ d%7=2 ∨ d%7=4

variable {x y : Row} {i : Phase} {m : Slot} {j : Int}

theorem guideHeld (ks : List Nat) (g : Held x (guide ks y) i) :
    Held (run x (12287*ks.length)) y (exec ks i) := by
  induction ks generalizing x i with
  | nil => exact g
  | cons k ks ih =>
    rw [guide] at g
    have a := ih (returned (o:=opcode k) (y:=guide ks y) g)
    rw [←run_add] at a
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm,exec]
    exact a

theorem guideSame (ks : List Nat) (l : j<0)
    (h : ∀r : Int,j+12287*↑ks.length≤r → r<0 → x r=y r) :
    guide ks x j=guide ks y j := by
  induction ks generalizing j with
  | nil => exact h j (by simp) l
  | cons k ks ih =>
    rw [guide,guide]
    apply turnSame _ l
    intro w p s
    apply ih s
    intro r a t
    rw [List.length_cons] at h
    exact h _ (by omega) t

theorem blockSame (l : j<0)
    (h : ∀r : Int,j+524288≤r → r<0 → x r=y r) :
    block x j=block y j := by
  apply firstSame l
  intro w p s
  apply guideSame middle s
  intro u a t
  apply lastSame t
  intro r b v
  have d : middle.length=33 := by decide
  exact h _ (by omega) v

set_option maxRecDepth 5000
set_option maxHeartbeats 4000000

theorem cycle (pulse : Bool) (m : Slot) :
    rotated 1291 (effect (opcode 5) (exec middle (arrive (image pulse (phase m)))))=
      phase (tick pulse m) := by decide +revert +kernel

theorem blockHeld (g : Held x (block y) (phase m)) (pulse : Bool) :
    Held (run (setPin x pulse) 524288) y (phase (tick pulse m)) := by
  have a := firstHeld (y:=guide middle (last y)) g pulse
  have b := guideHeld (y:=last y) middle a
  have c := lastHeld (y:=y) b
  rw [←run_add,←run_add,cycle] at c
  exact c

theorem blockQuiet (g : Held x (block y) (phase m)) :
    Held (run x 524288) y (phase (tick false m)) := by
  have h := blockHeld (m:=m) (y:=y) g false
  let z := batch (List.replicate 4 327684) (payload 0 (guide middle (last y)))
  rw [quiet (y:=z) (i:=phase m) g] at h
  exact h

end Rule30.ForwardLoom.B75.Meter
