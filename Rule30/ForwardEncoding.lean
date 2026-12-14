import Rule30.ForwardProgram

/-!
A finite register list and a single final instruction are effective
data for one seed. Its two periodic tails are independent of this list.
The terminal register may also be run with no preceding registers.
-/
namespace Rule30.Twin.Dual.Bank
open RingScan

structure Task where
  initial : List (Pair × Code)
  last : Pair × Code

def Task.data (u : Task) (i : Nat) := ((u.initial[i]?).getD u.last).1

def Task.program (u : Task) (i : Nat) := applyCode ((u.initial[i]?).getD u.last).2

def Task.tape (u : Task) := seed u.initial.length u.data u.program

structure Wall where
  onset : Nat
  length : Nat
  positive : 0<length
  covered : 122≤onset
  period : Repeats wallpaper onset length

theorem wall_exists : Nonempty Wall := by
  obtain ⟨b,r,h,_,q,_⟩ := fixed
  exact ⟨⟨b+122,r,h,by omega,fun j e => q _ (by omega)⟩⟩

def payload (n : Nat) (x : Tape) := List.ofFn (fun i : Fin n => x (n-1-i.val))

def wrap (l : Period) (size : List Bool → Nat) (x : List Bool → Tape) : Encoding where
  left := l
  right := ⟨[false],by decide⟩
  start := fun w => 1-(size w:Int)
  data := fun w => payload (size w) (x w)

theorem unwrap {l : Period} {size : List Bool → Nat} {x : List Bool → Tape} (w : List Bool)
    (a : ∀ m,l.read m=x w (size w+m)) : (wrap l size x).row w=row (x w) := by
  have len : (payload (size w) (x w)).length=size w := by simp [payload]
  funext i
  rw [Encoding.row,row]
  dsimp only [wrap]
  change (if i<1-(size w:Int) then l.read (1-(size w:Int)-i-1).toNat
    else if e : (i-(1-(size w:Int))).toNat<(payload (size w) (x w)).length
      then (payload (size w) (x w)).get ⟨_,e⟩
      else (⟨[false],by decide⟩ : Period).read ((i-(1-(size w:Int))).toNat-
        (payload (size w) (x w)).length))=_
  by_cases q : i<1-(size w:Int)
  · have h : ¬i>0 := by omega
    rw [if_pos q,if_neg h,a,show size w+(1-(size w:Int)-i-1).toNat=(-i).toNat by omega]
  rw [if_neg q]
  by_cases p : i>0
  · rw [if_pos p]
    have h : ¬(i-(1-(size w:Int))).toNat<(payload (size w) (x w)).length := by omega
    rw [dif_neg h]
    simp [Period.read]
  rw [if_neg p]
  have h : (i-(1-(size w:Int))).toNat<(payload (size w) (x w)).length := by omega
  rw [dif_pos h]
  have z : size w-1-(i-(1-(size w:Int))).toNat=(-i).toNat := by omega
  simp [payload]
  rw [z]

namespace Wall
variable (s : Wall)

def periodWord : Period where
  bits := List.ofFn (fun j : Fin s.length => wallpaper (s.onset+j.val))
  positive := by simpa using s.positive

def size (u : Task) := 110*u.initial.length+s.onset

def encoding (f : List Bool → Task) : Encoding :=
  wrap s.periodWord (fun w => s.size (f w)) (fun w => (f w).tape)

theorem period_read (u : Task) (m : Nat) :
    s.periodWord.read m=u.tape (s.size u+m) := by
  have a : s.periodWord.read m=wallpaper (s.onset+m%s.length) := by
    simp [Period.read,periodWord]
  have h := s.covered
  rw [a,Task.tape,size,Nat.add_assoc,tail_value _ _ _ (by omega)]
  have q : s.onset+m=s.onset+m%s.length+s.length*(m/s.length) := by
    have := Nat.div_add_mod m s.length
    omega
  rw [q,s.period.multiple _ _ (by omega)]

theorem row_eq (f : List Bool → Task) (w : List Bool) :
    (s.encoding f).row w=row (f w).tape :=
  unwrap w (s.period_read (f w))

end Wall
end Rule30.Twin.Dual.Bank
