import Rule30.BobbinLogicReturnCyclerTwinSlice

/-! Recover the lengths of both population words from the four
normalized outputs. The population multipliers are positive.
It is enough to try the first two control lengths through the size
of the output on the smallest sample. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Duo
open Action (act below)
open Energy (mass)
set_option Elab.async false

def image (h : Nat) (f : Frame) (x y : Nat) :=
  untag (send 0 (below (word (tag f) x y) (clock (board (word f 0 0)) h)))

def size (h : Nat) (f : Frame) (x y : Nat) := (image h f x y).ones.length

def west (h : Nat) (f : Frame) (k : Nat) := (size h f 1 0-size h f 0 0)/k
def east (h : Nat) (f : Frame) (k : Nat) := (size h f 0 1-size h f 0 0)/k

variable {h k i l j : Nat} {f g : Frame}

theorem imageOf (e : passage h true f (adjust g k i l j)) (x y : Nat) :
    image h f x y = send 0 (word g (k*x+i) (l*y+j)) := by
  have t := congrArg untag ((full.mp e.2.2.2 x y).2 rfl)
  rw [tagWord (adjust g k i l j),removeTag,adjusted] at t
  exact t

theorem sizeOf (e : passage h true f (adjust g k i l j)) (x y : Nat) :
    size h f x y = mass g.front+(k*x+i)*mass g.west+
      mass g.middle+(l*y+j)*mass g.east+mass g.last := by
  rw [size,imageOf e]
  change (Branch.sec _ 0).length=_
  simp only [mass.length,word,mass.join,mass.repEq]

theorem westOf (e : passage h true f (adjust g k i l j)) (p : 0<k) :
    west h f k=mass g.west := by
  have a : size h f 1 0-size h f 0 0=k*mass g.west := by
    simp only [sizeOf e,Nat.mul_one,Nat.mul_zero,Nat.zero_add,Nat.add_mul]
    omega
  rw [west,a,Nat.mul_div_cancel_left _ p]

theorem eastOf (e : passage h true f (adjust g k i l j)) (q : 0<l) :
    east h f l=mass g.east := by
  have a : size h f 0 1-size h f 0 0=l*mass g.east := by
    simp only [sizeOf e,Nat.mul_one,Nat.mul_zero,Nat.zero_add,Nat.add_mul]
    omega
  rw [east,a,Nat.mul_div_cancel_left _ q]

/-- A candidate depends on two split locations and four shifts. -/
def candidate (h : Nat) (f : Frame) (k i l j a b : Nat) (p q r s : Digit) :=
  recover (image h f 1 1) (k+i) (l+j)
    a (west h f k) b (east h f l) p q r s

theorem includes (e : passage h true f (adjust g k i l j)) (p : 0<k) (q : 0<l) :
    ∃ a b : Fin (size h f 0 0+1), ∃ u v w z : Digit,
      candidate h f k i l j a.val b.val u v w z=normalize g := by
  have y := sizeOf e 0 0
  refine ⟨⟨mass g.front,by omega⟩,⟨mass g.middle,by omega⟩,
    (send 0 g.front).write,(send 0 g.west).write,(send 0 g.middle).write,
    (send 0 g.east).write,?_⟩
  dsimp only
  rw [candidate,westOf e p,eastOf e q,imageOf e,Nat.mul_one,Nat.mul_one]
  obtain ⟨m,c⟩ : ∃m,k+i=m+1 := ⟨k+i-1,by omega⟩
  obtain ⟨n,d⟩ : ∃n,l+j=n+1 := ⟨l+j-1,by omega⟩
  rw [c,d,reconstruct]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Duo
