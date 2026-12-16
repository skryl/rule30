import Rule30.CopperDamaskQuery

/-! Before a high request the three-state register tracks prefix parity. The first high traps the third state. The latch returns that decision on the two live rails. -/
namespace Rule30.Copper.Damask
open ForwardLoom.Switch
open Rule30.Copper.Weft (board padded tick place date count scriptSize)
open ForwardLoom.Toggle (atSite)
open Rotor.Front.Pair.Compass.Queue.Flare (site bit same)
open Rule30.Copper.Weft (Script)
open Rule30.Copper.Skein (pin)
open Twill (delta Lens display restore early last running cell gate acc)
set_option Elab.async false

structure Kit (α : Type) where
  flag : α → Bool
  request : α → Lens
  n : Nat
  bit : α → Bool → Nat → Lens

def trap (f : Lens) : Command
  | .first => if f true then .third else .first
  | .second => if f false then .third else .second
  | .third => .third

def latch : Command
  | .third => .first
  | _ => .second

theorem trapPin (f : Lens) (q : Bool) :
    trap f (pin q)=if f q then .third else pin q := by
  cases q <;> rfl

variable {α : Type} (k : Kit α)

def probe (x : α) : Script :=
  [delta (k.flag x)]++gate (k.request x)++[trap (k.request x)]

def walk (w : List α) := w.flatMap (probe k)
def head (w : List α) := [delta true]++walk k w++[latch]

def choice (q : Bool) : List α → Bool
  | [] => false
  | x::u =>
    let b := q ^^ k.flag x
    k.request x b || choice b u

theorem walked (x : α) (s : State) :
    (probe k x).foldl applyTo s=trap (k.request x) (delta (k.flag x) s) := by
  rw [probe,List.foldl_append,List.foldl_append,Twill.carries];rfl

theorem trapped (u : List α) : (walk k u).foldl applyTo .third=.third := by
  induction u with
  | nil => rfl
  | cons x u ih =>
    rw [walk,List.flatMap_cons,List.foldl_append,walked,
      show delta (k.flag x) .third=.third by cases k.flag x <;> rfl]
    exact ih

theorem capture (u : List α) (q : Bool) :
    (walk k u).foldl applyTo (pin q)=
      if choice k q u then .third else pin (q ^^ acc k.flag u) := by
  induction u generalizing q with
  | nil => simp [walk,choice,acc]
  | cons x u ih =>
    rw [walk,List.flatMap_cons,←walk,List.foldl_append,walked,Twill.moves,trapPin,choice,
      Twill.consAcc,←Bool.xor_assoc]
    cases e : k.request x (q ^^ k.flag x)
    · exact ih _
    exact trapped _ _

theorem result (w : List α) : (head k w).foldl applyTo .first=pin (choice k false w) := by
  rw [head,List.foldl_append,List.foldl_append,
    show List.foldl applyTo State.first [delta true]=pin false by rfl,capture]
  cases choice k false w <;> cases acc k.flag w <;> rfl

theorem walkSize (w : List α) : (walk k w).length=4*w.length := by
  induction w with
  | nil => rfl
  | cons x u ih =>
    rw [walk,List.flatMap_cons,List.length_append,←walk,ih,
      show (probe k x).length=4 by rfl,List.length_cons];omega

theorem headSize (w : List α) : (head k w).length=4*w.length+2 := by
  rw [head,List.length_append,List.length_append,walkSize,List.length_singleton,
    List.length_singleton];omega

end Rule30.Copper.Damask
