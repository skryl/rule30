import Rule30.TransitRippleCycle

/-!
An autonomous counter with a nonlinear three-bit command source.
The four possible controller orbits use four finite base words.
Advancing a base word by the stored phase and upper count gives
an effective finite initial word for every input.
-/
namespace Rule30.Transit.Ripple
open Ruler (frame)

structure State where
  q : Low
  y : Nat
  deriving DecidableEq, Repr

def Low.value (q : Low) := (!q.e).toNat+2*(!q.h).toNat
def State.number (s : State) := s.q.value+4*s.y
def State.next (s : State) : State := ⟨s.q.next,s.y+s.q.active.toNat⟩
def State.iter (s : State) : Nat → State
  | 0 => s
  | n+1 => (s.iter n).next

def input (a b d : Bool) (n : Nat) : State :=
  ⟨⟨a,b,d,decide (n%2=0),decide (n%4<2)⟩,n/4⟩

def State.offset (s : State) := 8*s.y+s.q.phase
def State.encode (s : State) := frame s.q.root.seed (128*s.offset)

theorem input.number (a b d : Bool) (n : Nat) : (input a b d n).number=n := by
  simp only [input,State.number,Low.value,Bool.toNat]
  by_cases u : n%2=0 <;> by_cases v : n%4<2 <;> simp [u,v] <;> omega

theorem Low.value_next (q : Low) :
    q.next.value+4*q.active.toNat=q.value+q.d.toNat := by
  cases q
  exact (show ∀ a b d e h : Bool, let z : Low := ⟨a,b,d,e,h⟩
    z.next.value+4*z.active.toNat=z.value+z.d.toNat by decide) _ _ _ _ _

namespace State
variable (s : State)

theorem operation : s.next.number=s.number+s.q.d.toNat := by
  have := s.q.value_next
  unfold next number
  simp only
  omega

theorem clock : s.next.offset=s.offset+1 := by
  simp only [next,offset,Low.step]
  cases h : s.q.active with
  | false => simp;omega
  | true => rw [s.q.carry.mp h];simp;omega

theorem elapsed (k : Nat) : (s.iter k).offset=s.offset+k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iter,clock,ih,Nat.add_assoc]

theorem low (k : Nat) : (s.iter k).q=s.q.iter k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iter,next,Low.iter];simp [ih]

theorem cycle (n : Nat) : s.iter (8*n)=⟨s.q,s.y+n⟩ := by
  have eq := s.elapsed (8*n)
  have h : (s.iter (8*n)).q=s.q := by rw [low,Low.cycles]
  unfold offset at eq
  rw [h] at eq
  have e : (s.iter (8*n)).y=s.y+n := by omega
  exact (show s.iter (8*n)=⟨(s.iter (8*n)).q,(s.iter (8*n)).y⟩ from rfl).trans (by rw [h,e])

theorem growth (n : Nat) : (s.iter (8*n)).number=s.number+4*n := by
  rw [cycle]
  unfold number
  simp only
  omega

theorem ready : Ready s.encode s.q := by
  have r := s.q.root.ready.iter s.offset
  rw [offset,Low.iter_add,Low.cycles,Low.back] at r
  exact r

theorem finite (j : Int) (out : j<15-2*↑(128*s.offset:Nat) ∨ 37<j) :
    s.encode j=false := by
  rcases out with left|right
  · exact (s.q.root_edge.after (128*s.offset)).2 _ (by omega)
  exact s.ready.end j right

theorem advance : frame s.encode 128=s.next.encode := by
  rw [encode,encode,clock,← Ruler.add,Nat.mul_succ]
  exact congrArg (fun q : Low => frame q.seed (128*s.offset+128)) s.q.stable.symm

/-- Equality of infinite rows in the frame moving one cell per tick.
No replacement of the tape, command cells or wake is made. -/
theorem forever (k : Nat) : frame s.encode (128*k)=(s.iter k).encode := by
  induction k with
  | zero => rw [iter,Nat.mul_zero,Ruler.origin]
  | succ k ih => rw [Nat.mul_succ,Ruler.add,ih,advance,iter]

theorem read (k : Nat) : observe (frame s.encode (128*k))=(s.iter k).q := by
  rw [forever];exact (s.iter k).ready.observe

/-- Both instructions occur in each orbit from any starting input. -/
theorem both (k : Nat) :
    (s.iter (k+4)).q.d= !(s.iter k).q.d := by
  rw [low,low,Low.iter_add,Low.opposite]

end State
end Rule30.Transit.Ripple
