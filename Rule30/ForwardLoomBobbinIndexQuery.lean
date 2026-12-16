import Rule30.ForwardLoomBobbinIndexSlot

/-! Weighted indexing with a common clock. Complement copies before the table and direct copies after it keep the length and total number of expanding records fixed. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Index
open HiddenTile.Ivy.Fifo (Word line table takeOne tick)
set_option maxHeartbeats 1600000

def twice (u : Word) := u++u
def front (u : Word) := twice (u.map Bool.not)
def program (u f : Word) (m : Nat) := front u++cards m f++twice u
def input (u f : Word) (m : Nat) := raised (program u f m)
def span (n q m : Nat) := 4*n+(m+2)*q
def mass (n q : Nat) := 2*n+q
def query (n q m j s : Nat) :=
  place (span n q m) (mass n q) (m+2) (2*n+(m+2)*(2*(n+j))+(m+2)) s

theorem complement (u : Word) :
    (u.map Bool.not).count true+u.count true=u.length := by
  induction u with
  | nil => rfl
  | cons b u ih => cases b <;> simp [List.count_cons] <;> omega

theorem layout (u f : Word) (m : Nat) :
    (program u f m).length=span u.length f.length m ∧
    (program u f m).count true=mass u.length f.length ∧
    (input u f m).length=5*span u.length f.length m+4 := by
  have c := complement u
  have s := shape m f
  simp only [input,seed,program,front,twice,List.length_append,
    List.length_map,List.count_append,span,mass]
  omega

theorem target (u a : Word) (m j : Nat) (h : a.length=u.count true+j) :
    let p := front u++cards m a
    p.length+(m+2)*p.count true+(m+2)=
      2*u.length+(m+2)*(2*(u.length+j))+(m+2) := by
  have c := complement u
  dsimp only [front,twice]
  rw [List.length_append,List.length_append,List.length_map,(shape m a).1,
    List.count_append,List.count_append,(shape m a).2]
  rw [Nat.add_assoc _ ((m+2)*a.length),←Nat.mul_add]
  have w : a.length+((u.map Bool.not).count true+(u.map Bool.not).count true+a.length)=
      2*(u.length+j) := by omega
  rw [w,Nat.two_mul u.length]

/-- The word f is fixed by the programmer. Only the data u varies.
Entry (weight u + j) controls a real write at a command that can be
set in advance using just the lengths, requested delay and output index. -/
theorem lookup (u a v : Word) (b : Bool) (m j s : Nat) (l : s<3) (h : a.length=u.count true+j) :
    let f := a++b::v
    codes (input u f m) (query u.length f.length m j s) s b := by
  let f := a++b::v
  have e : program u f m=(front u++cards m a)++card m b++(cards m v++twice u) := by
    simp only [program,f,cards,List.flatMap_append,List.flatMap_cons,List.append_assoc]
  have t := hit (front u++cards m a) (cards m v++twice u) m b s l
  dsimp only at t
  rw [←e,(layout u f m).1,(layout u f m).2.1,target u a m j h] at t
  exact t

theorem get (u f : Word) (m j s : Nat) (l : s<3) (ok : u.count true+j<f.length) :
    codes (input u f m) (query u.length f.length m j s) s f[u.count true+j] := by
  let i := u.count true+j
  have h : (f.take i).length=i := by rw [List.length_take,Nat.min_eq_left (Nat.le_of_lt ok)]
  have e : f.take i++f[i]::f.drop (i+1)=f := by
    rw [←List.drop_eq_getElem_cons ok,List.take_append_drop]
  have t := lookup u (f.take i) (f.drop (i+1)) f[i] m j s l h
  dsimp only at t
  rw [e] at t
  exact t

end Rule30.ForwardLoom.Bobbin.Fifo.Index
