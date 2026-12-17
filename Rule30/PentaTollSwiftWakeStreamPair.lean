import Rule30.PentaTollSwiftWakeStream

/-!
A single marker suffices for simultaneous binary operations. The
first two consecutive stream bits at the even sites count up modulo
four. The two adjacent cells in the same moving block count down.
No phase, word size or instruction sequence is placed in the row.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Stream
open Rotor.Front.Pair.Compass.Pulse (dark)
set_option Elab.async false
set_option maxHeartbeats 1500000

variable {x : Row}

def pair (x : Row) (j : Nat) := (read x j 0).toNat+2*(read x j 1).toNat
def adjacent (x : Row) (j : Nat) :=
  (Ruler.frame x j 0).toNat+2*(Ruler.frame x j (-1)).toNat

theorem step (x : Row) (t : Nat) (j : Int) :
    Ruler.frame x (t+1) j=
      (Ruler.frame x t j ^^ (Ruler.frame x t (j+1) || Ruler.frame x t (j+2))) :=
  tick x j t

theorem once (x : Row) (j : Int) :
    Ruler.frame x 1 j=(x j ^^ (x (j+1) || x (j+2))) := by
  have h := step x 0 j
  rw [Ruler.origin] at h
  exact h

theorem Mark.one (h : Mark x) :
    Ruler.frame x 1 1=true ∧ Ruler.frame x 1 2=true ∧
    Ruler.frame x 1 0=x 0 ∧ Ruler.frame x 1 (-1)=(x (-1) ^^ x 0) := by
  obtain ⟨a,b,c,z⟩ := h
  simp only [once,show (1:Int)+1=2 by decide,show (1:Int)+2=3 by decide,
    show (2:Int)+1=3 by decide,show (2:Int)+2=4 by decide,
    show (-1:Int)+1=0 by decide,show (-1:Int)+2=1 by decide,Int.zero_add,
    a,b,c,z 4 (by decide)]
  simp

theorem Mark.back (h : Mark x) : Mark (Ruler.frame x 2) := by
  obtain ⟨a,b,_⟩ := h.one
  have c := marker h 1
  have z := dark h.2.2.2 2
  refine ⟨?_,?_,marker h 2,z.2⟩
  · rw [show 2=1+1 by decide,step,a,show (1:Int)+1=2 by decide,b];rfl
  rw [show 2=1+1 by decide,step,b,show (2:Int)+1=3 by decide,c];rfl

theorem Mark.shift (h : Mark x) (m : Nat) : Mark (Ruler.frame x (2*m)) := by
  induction m with
  | zero => simpa only [Nat.mul_zero,Ruler.origin]
  | succ m ih => rw [Nat.mul_succ,Ruler.add];exact ih.back

theorem Mark.parallel (h : Mark x) :
    Ruler.frame x 2 0=(!x 0) ∧ Ruler.frame x 2 (-1)=(x (-1) ^^ !x 0) := by
  obtain ⟨a,b,c,d⟩ := h.one
  rw [show 2=1+1 by decide,step x 1 0,step x 1 (-1),Int.zero_add,Int.zero_add,
    show (-1:Int)+1=0 by decide,show (-1:Int)+2=1 by decide,a,b,c,d]
  exact (show ∀ a b : Bool,
    (a ^^ (true || true))=(!a) ∧ ((b ^^ a) ^^ (a || true))=(b ^^ !a) by decide) _ _

theorem later (x : Row) (j k m : Nat) :
    read x (j+m) k=read (Ruler.frame x j) m k := by
  rw [frame,frame,Nat.add_assoc,Ruler.add]

theorem start (h : Mark x) :
    read x 0 0=x 0 ∧ read x 0 1=(x (-1) ^^ x 0) := by
  refine ⟨rfl,?_⟩
  rw [frame]
  exact h.one.2.2.2

theorem increment (h : Mark x) (m : Nat) :
    read x (2*m+2) 0=(!read x (2*m) 0) ∧
    read x (2*m+2) 1=(read x (2*m) 1 ^^ read x (2*m) 0) := by
  have old := start (h.shift m)
  have fresh := start (h.shift (m+1))
  rw [Nat.mul_succ,Ruler.add,(h.shift m).parallel.1,(h.shift m).parallel.2] at fresh
  have get (i : Nat) (k : Nat) : read x i k=read (Ruler.frame x i) 0 k := later x i k 0
  rw [get (2*m+2),get (2*m+2),get (2*m),get (2*m),old.1,old.2]
  rw [show Ruler.frame x (2*m+2)=Ruler.frame (Ruler.frame x (2*m)) 2 from Ruler.add _ _ _,
    fresh.1,fresh.2]
  exact (show ∀ a b : Bool,(!a)=(!a) ∧ ((b ^^ !a) ^^ !a)=((b ^^ a) ^^ a) by decide) _ _

theorem counts (h : Mark x) (m : Nat) :
    pair x (2*m+2)=(pair x (2*m)+1)%4 ∧
    adjacent x (2*m+2)=(adjacent x (2*m)+3)%4 := by
  obtain ⟨a,b⟩ := increment h m
  obtain ⟨s,t⟩ := (h.shift m).parallel
  rw [pair,pair,a,b,adjacent,adjacent,Ruler.add x (2*m) 2,s,t]
  constructor
  · cases read x (2*m) 0 <;> cases read x (2*m) 1 <;> decide
  cases Ruler.frame x (2*m) 0 <;> cases Ruler.frame x (2*m) (-1) <;> decide

theorem value (h : Mark x) (m : Nat) :
    pair x (2*m)=(pair x 0+m)%4 ∧ adjacent x (2*m)=(adjacent x 0+3*m)%4 := by
  induction m with
  | zero =>
    rw [Nat.mul_zero,Nat.add_zero,Nat.add_zero]
    constructor
    · unfold pair
      cases read x 0 0 <;> cases read x 0 1 <;> decide
    unfold adjacent
    cases Ruler.frame x 0 0 <;> cases Ruler.frame x 0 (-1) <;> decide
  | succ m ih =>
    obtain ⟨a,b⟩ := counts h m
    rw [Nat.mul_succ,a,b,ih.1,ih.2,Nat.mul_succ]
    omega

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Stream
