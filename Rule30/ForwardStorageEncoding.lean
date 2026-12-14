import Rule30.ForwardStorageEndless
import Rule30.ForwardEncoding

/-!
One pair of periodic backgrounds for every ordinary input and both
comparison inputs. A finite data word supplies two header bits and
then independent pairs, in order.
-/
namespace Rule30.Twin.Dual.Storage
open RingScan

structure Payload where
  cells : Tape
  offset : Nat
  depth : Nat
  aligned : ∀ j≥depth,cells (offset+j)=wallpaper j

def Payload.ofReady {x : Tape} {i : Nat} {s : Bool} (u : List Pair)
    (a : Ready x (installed u) i s) : Payload where
  cells := x
  offset := base i
  depth := 54*u.length
  aligned := a.aligned (ended u)

theorem Payload.contents {x : Tape} {i : Nat} {s : Bool} (u : List Pair)
    (a : Ready x (installed u) i s) : (Payload.ofReady u a).cells=x := rfl

def original (h : Pair) (u : List Pair) :=
  Payload.ofReady u (initial h (installed u))

def prepared (h : Pair) (u : List Pair) (n : Nat) :=
  Payload.ofReady u (active h (installed u) (rank n))

def comparison (h : Pair) (u : List Pair) (n i : Nat) (e : Pair) :=
  Payload.ofReady u ((resume h (installed u) i e).advance (rank n-(i+1)))

def unpack : List Bool → List Pair
  | [] => []
  | [a] => [⟨a,false⟩]
  | a::b::t => ⟨a,b⟩::unpack t

def pack : List Pair → List Bool
  | [] => []
  | d::u => d.a::d.b::pack u

theorem parsed (u : List Pair) : unpack (pack u)=u := by
  induction u with
  | nil => rfl
  | cons d u ih => rw [pack,unpack,ih]

def casesOf (f : Pair → List Pair → Payload) (x : List Bool) :=
  match unpack x with
  | [] => f blank []
  | h::u => f h u

theorem reads (f : Pair → List Pair → Payload) (h : Pair) (u : List Pair) :
    casesOf f (pack (h::u))=f h u := by rw [casesOf,parsed]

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

def size (u : Payload) := u.offset+(w.onset+w.length*u.depth)

def encoding (f : Pair → List Pair → Payload) : Encoding :=
  Bank.wrap w.periodWord (fun x => w.size (casesOf f x)) (fun x => (casesOf f x).cells)

theorem period_read (u : Payload) (m : Nat) : w.periodWord.read m=u.cells (w.size u+m) := by
  have b := Nat.le_mul_of_pos_left u.depth w.positive
  have a : w.periodWord.read m=wallpaper (w.onset+m%w.length) := by
    simp [periodWord,Period.read]
  have q : w.onset+w.length*u.depth+m=w.onset+m%w.length+w.length*(u.depth+m/w.length) := by
    have := Nat.div_add_mod m w.length
    rw [Nat.mul_add]
    omega
  rw [a,size,Nat.add_assoc,u.aligned _ (by omega),q,w.period.multiple _ _ (by omega)]

theorem row_eq (f : Pair → List Pair → Payload) (h : Pair) (u : List Pair) :
    (w.encoding f).row (pack (h::u))=row (f h u).cells := by
  have z : ∀ x,(w.encoding f).row x=row (casesOf f x).cells :=
    fun x => Bank.unwrap x (w.period_read (casesOf f x))
  rw [z,reads]

theorem ordinary (h : Pair) (u : List Pair) :
    (w.encoding original).row (pack (h::u))=row (seed h (installed u)) :=
  w.row_eq _ _ _

theorem primed (h : Pair) (u : List Pair) (n : Nat) :
    (w.encoding (fun h u => prepared h u n)).row (pack (h::u))=
      row (prime h (installed u) n) :=
  by rw [row_eq,prepared,Payload.contents,prime]

theorem altered (h : Pair) (u : List Pair) (n i : Nat) (e : Pair) :
    (w.encoding (fun h u => comparison h u n i e)).row (pack (h::u))=
      row (alternative h (installed u) n i e) :=
  by rw [row_eq,comparison,Payload.contents,alternative]

end Wall
end Rule30.Twin.Dual.Storage
