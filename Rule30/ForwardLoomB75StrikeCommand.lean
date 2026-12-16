import Rule30.ForwardLoomB75StrikeRegion

namespace Rule30.ForwardLoom.B75.Strike
open Rule30.HiddenTile
open Rule30.HiddenTile.Holly
open Rule30.HiddenTile.Holly.Home.Nine
open Rule30.Recurrent (frame)
open Rule30.HiddenTile.Fir (view)
open Rule30.Routing.Op (LeftEq)
set_option Elab.async false

open Meter (spins spinCost)
open Home (loadSame)

abbrev Cmd := Fin 8 × Fin 46
def op (c : Cmd) := opcode c.1.val
def extra (c : Cmd) := c.2.val
def tail (c : Cmd) := (op c).post ++ spins (extra c)
def duration (c : Cmd) := length (extra c)
def prefixCount (c : Cmd) := cost (op c).pre
def enter (c : Cmd) (i : Phase) := apply (op c).pre i
def change (c : Cmd) (i : Phase) := Meter.rotated (extra c) (effect (op c) i)
def instruction (c : Cmd) (y : Row) := load (op c).pre (control (extra c) (tail c) y)

theorem short (c : Cmd) : prefixCount c≤5 := (op c).bound

theorem normalOp (c : Cmd) : (op c).alt=false :=
  (by decide +kernel : ∀i : Fin 8,(opcode i.val).alt=false) c.1

theorem fit (c : Cmd) : cost (tail c)+prefixCount c=5+extra c := by
  have a := (op c).fits
  rw [normalOp,show (landing false).length=5 by rfl] at a
  rw [tail,cost.add,spinCost,prefixCount]
  omega

variable {x y : Row} {i : Phase} {j : Int}

theorem launch (c : Cmd) (g : Held x (instruction c y) i) :
    Takes x y (enter c i) (extra c) (13*prefixCount c) (prefixCount c) (tail c) := by
  refine ⟨by unfold depth;omega,?_⟩
  rw [←docked]
  exact Held.step (a:=(op c).pre) (y:=control (extra c) (tail c) y) g

theorem ordinary (c : Cmd) (g : Held x (instruction c y) i) :
    Region x (duration c) False ∧ Held (run x (duration c)) y (change c i) := by
  have a := launch c (y:=y) g
  have w := short c
  refine ⟨a.region (by omega) (by omega) (Nat.le_of_lt_succ c.2.isLt)
    (by omega) ⟨False.elim,fun h => (by have := h.1;omega)⟩ (Nat.le_refl _),?_⟩
  have r := a.read (fit c)
  rw [Nat.add_sub_cancel,tail,apply.add,Meter.spinApply] at r
  rw [change,effect,normalOp]
  exact r

theorem instructionSame (c : Cmd) (l : j<0)
    (h : ∀t : Int,j+↑(duration c)≤t → t<0 → x t=y t) :
    instruction c x j=instruction c y j := by
  apply loadSame (op c).pre l
  intro u a b
  apply controlSame b (fit c)
  intro t q z
  unfold prefixCount at q
  exact h _ (by unfold duration;omega) z

def pack : List Cmd → Row → Row
  | [],y => y
  | c::cs,y => instruction c (pack cs y)
def execute : List Cmd → Phase → Phase
  | [],i => i
  | c::cs,i => execute cs (change c i)
def elapsed : List Cmd → Nat
  | [] => 0
  | c::cs => duration c + elapsed cs

theorem packSame (cs : List Cmd) (l : j<0)
    (h : ∀t : Int,j+↑(elapsed cs)≤t → t<0 → x t=y t) :
    pack cs x j=pack cs y j := by
  induction cs generalizing j with
  | nil => exact h _ (by simp [elapsed]) l
  | cons c cs ih =>
    rw [pack,pack]
    apply instructionSame c l
    intro u a b
    apply ih b
    intro t q z
    rw [elapsed] at h
    exact h _ (by omega) z

theorem extend {r : Nat} {mark : Prop} (cs : List Cmd)
    (u : Region x r mark) (g : Held (run x r) (pack cs y) i) :
    Region x (r+elapsed cs) mark ∧
    Held (run x (r+elapsed cs)) y (execute cs i) := by
  induction cs generalizing i r with
  | nil => exact ⟨u,g⟩
  | cons c cs ih =>
    rw [pack] at g
    obtain ⟨v,w⟩ := ordinary c (y:=pack cs y) g
    rw [←run_add] at w
    rw [elapsed,←Nat.add_assoc,execute]
    exact ih (u.append v) w

end Rule30.ForwardLoom.B75.Strike
