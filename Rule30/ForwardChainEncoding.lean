import Rule30.ForwardChainDefaults
import Rule30.ForwardEncoding

/-!
An effective finite input between two fixed periodic backgrounds.
A list gives arbitrary data and gap lengths. A finite shift aligns
the background phase even when these lengths vary.
-/
namespace Rule30.Twin.Dual.Chain
open RingScan

structure Task where
  select : Bool
  program : Program
  count : Nat
  fixed : shift program count=defaults

def Task.ofList (s : Bool) (l : List Command) : Task where
  select := s
  program := fun i => (l[i]?).getD invert
  count := l.length
  fixed := by
    funext j
    rw [shift,List.getElem?_eq_none (by omega)]
    rfl

def Task.modify (u : Task) (i : Nat) (d : Cell) (a : i<u.count) : Task where
  select := u.select
  program := change u.program i d
  count := u.count
  fixed := by
    funext j
    rw [shift,change,if_neg (by omega)]
    exact congrFun u.fixed j

def Task.tape (u : Task) := seed u.program u.select

structure Wall where
  onset : Nat
  length : Nat
  positive : 0<length
  period : Repeats wallpaper onset length

theorem wall_exists : Nonempty Wall := by
  obtain ⟨b,r,h,_,q⟩ := repeating
  exact ⟨⟨b,r,h,q⟩⟩

namespace Wall
variable (w : Wall)

def periodWord : Period where
  bits := List.ofFn (fun j : Fin w.length => wallpaper (w.onset+j.val))
  positive := by simpa using w.positive

def padding (n : Nat) := w.onset+w.length*(91*n)-89*n

def size (u : Task) := base u.program u.count+w.padding u.count

def encoding (f : List Bool → Task) : Encoding :=
  Bank.wrap w.periodWord (fun x => w.size (f x)) (fun x => (f x).tape)

theorem period_read (u : Task) (m : Nat) :
    w.periodWord.read m=u.tape (w.size u+m) := by
  have a : w.periodWord.read m=wallpaper (w.onset+m%w.length) := by
    simp [periodWord,Period.read]
  have b := Nat.le_mul_of_pos_left (91*u.count) w.positive
  have q : 89*u.count+(w.padding u.count+m)=
      w.onset+m%w.length+w.length*(91*u.count+m/w.length) := by
    have := Nat.div_add_mod m w.length
    rw [padding,Nat.mul_add]
    omega
  rw [a,Task.tape,size,Nat.add_assoc,aligned _ _ _ u.fixed _ (by unfold padding;omega),
    q,w.period.multiple _ _ (by omega)]

theorem row_eq (f : List Bool → Task) (x : List Bool) :
    (w.encoding f).row x=row (f x).tape :=
  Bank.unwrap x (w.period_read (f x))

end Wall
end Rule30.Twin.Dual.Chain
