import Rule30.CopperSpindleSource
import Rule30.CopperSkeinSignal

/-! One independent instruction per input bit and one closing inversion. Each site in the initial Rule 30 row uses at most one literal. -/
namespace Rule30.Copper.Spindle
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Track (machine)
open ForwardLoom.Switch
open Rule30.Copper.Weft (board padded tick place date Script)
open Skein (pin report first altered)
open Rotor.Front.Pair.Compass.Queue.Flare.Copy renaming flip → switchBit
set_option Elab.async false

def drive (b : Bool) : Command
  | .first => pin (!b)
  | .second => pin b
  | .third => .third

def script (w : Word) := w.map drive
def program (w : Word) := script w++[drive true]
def encoding := code (fun w => padded 0 (program w)) (fun _ => .first)
def start (w : Word) := board (program w) .first
def probe (n : Nat) (i : Int) := Weft.owner (n+1) i

theorem steps (w : Word) : (script w).length=w.length := List.length_map _
theorem total (w : Word) : (program w).length=w.length+1 := by
  rw [program,List.length_append,steps];rfl

theorem literal (i : Int) (u v : Word) (l : u.length=v.length)
    (h : u[probe u.length i]?=v[probe u.length i]?) : encoding.row u i=encoding.row v i := by
  rw [encoding,encoded,encoded]
  apply Weft.isolated
  · rw [total,total,l]
  rw [total,←probe,program,program]
  by_cases b : probe u.length i<u.length
  · rw [List.getElem?_append_left (by rw [steps];omega),
      List.getElem?_append_left (by rw [steps];omega),script,script,List.getElem?_map,
      List.getElem?_map,h]
  rw [List.getElem?_append_right (by rw [steps];omega),
    List.getElem?_append_right (by rw [steps];omega),steps,steps,l]

def pick (u : Word) : Row := fun i =>
  let a := u[probe u.length i]?.getD false
  encoding.row (List.replicate u.length a) i

theorem masks (w : Word) : pick w=start w := by
  have g : pick w=encoding.row w := by
    funext i
    symm
    apply literal
    · simp
    by_cases h : probe w.length i<w.length
    · simp [List.getElem?_eq_getElem h,List.getElem?_replicate,h]
    simp [List.getElem?_eq_none (Nat.le_of_not_lt h),List.getElem?_replicate,h]
  rw [g,encoding,encoded]
  rfl

theorem join (u v : Word) : program (u++v)=script u++program v := by
  rw [program,program,script,List.map_append,List.append_assoc];rfl

theorem massJoin (u v : Word) : mass (u++v)=mass u+mass v := by
  rw [mass,List.filter_append,List.length_append];rfl

theorem parity (u v : Word) : active (u++v)=(active u == active v) := by
  unfold active
  rw [massJoin]
  by_cases x : mass u%2=0 <;> by_cases y : mass v%2=0 <;> simp [x,y] <;> omega

theorem carried (u : Word) (b : Bool) :
    (script u).foldl applyTo (pin b)=pin (b == active u) := by
  induction u generalizing b with
  | nil => cases b <;> rfl
  | cons a u ih =>
    rw [show script (a::u)=drive a::script u by rfl,List.foldl_cons,applyTo,
      show drive a (pin b)=pin (b ^^ a) by cases a <;> cases b <;> rfl,ih,
      show active (a::u)=((!a)==active u) by
        rw [show a::u=[a]++u by rfl,parity];cases a <;> rfl]
    cases b <;> cases a <;> cases active u <;> rfl

theorem boundary (u : Word) : (script u).foldl applyTo .first=pin (active u) := by
  rw [show State.first=pin true by rfl,carried]
  simp

theorem done (u : Word) (b : Bool) :
    (program u).foldl applyTo (pin b)=.first ↔ b≠active u := by
  rw [program,List.foldl_append,carried]
  cases b <;> cases active u <;> decide

end Rule30.Copper.Spindle
