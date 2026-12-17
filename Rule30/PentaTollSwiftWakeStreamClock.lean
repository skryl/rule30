import Rule30.PentaTollSwiftWakeStreamBatch

/-!
The clock phase is a raw cell immediately east of the reading site.
Equal phases and equal n-slot streams give equal future streams for
all later stations. Conversely, different states never coalesce.
Both phases permit every n-bit assignment.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Stream
set_option Elab.async false
set_option maxHeartbeats 1600000

variable {x y : Row} {i j : Nat}

def phase (x : Row) (j : Nat) := run x j (↑j+1)
def Same (x : Row) (i : Nat) (y : Row) (j n : Nat) :=
  phase x i=phase y j ∧ ∀ k,k<n → read x i k=read y j k

theorem clock (h : Mark x) (i : Nat) : phase x i=decide (i%2=1) := by
  have eq : phase x i=Ruler.frame x i 1 := by rw [phase,Ruler.frame,Int.add_comm]
  rw [eq]
  obtain ⟨m,rfl|rfl⟩ : ∃ m,i=2*m ∨ i=2*m+1 := ⟨i/2,by omega⟩
  · rw [(h.shift m).1,show 2*m%2=0 by omega];rfl
  rw [Ruler.add,(h.shift m).one.1,show (2*m+1)%2=1 by omega]
  rfl

theorem synchronized (a : Mark x) (b : Mark y) :
    phase x i=phase y j ↔ i%2=j%2 := by
  rw [clock a,clock b,decide_eq_decide]
  omega

theorem transfer (a : Mark x) (b : Mark y) (i j n d : Nat) :
    Same x i y j n ↔ Same x (i+d) y (j+d) n := by
  rw [Same,Same,synchronized a b,synchronized a b]
  by_cases v : i%2=j%2
  · have p : (i+d)%2=(j+d)%2 := by omega
    rw [and_iff_right v,and_iff_right p]
    have left (m k : Nat) :
        read x (i+m) k=read (Ruler.frame x (2*(i/2))) (i%2+m) k := by
      rw [←later,show 2*(i/2)+(i%2+m)=i+m by omega]
    have right (m k : Nat) :
        read y (j+m) k=read (Ruler.frame y (2*(j/2))) (i%2+m) k := by
      rw [←later,show 2*(j/2)+(i%2+m)=j+m by omega]
    have z := retained (a.shift (i/2)) (b.shift (j/2)) n (i%2+0) (i%2+d)
    simp only [←left,←right] at z
    exact z
  have p : (i+d)%2≠(j+d)%2 := by omega
  simp [v,p]

theorem every (n : Nat) (q : Bool) (f : Nat → Bool) :
    ∃ w : List Bool,w.length=n ∧
      phase (machine.row w) q.toNat=q ∧
      ∀ k,k<n → read (machine.row w) q.toNat k=f k := by
  obtain ⟨w,l,a⟩ := capacity q.toNat n f
  refine ⟨w,l,?_,?_⟩
  · rw [built,clock (mark w)]
    cases q <;> decide
  rw [built]
  exact a

theorem cycling (h : Mark x) (n i : Nat) : Same x i x (i+length n) n := by
  have e : length n=2*(2^(n+1)) := by rw [length,Nat.pow_succ 2 (n+1),Nat.mul_comm]
  refine ⟨(synchronized h h).mpr (by omega),fun k l => ?_⟩
  have f := period h i 1 l
  rw [Nat.mul_one] at f
  exact f.symm

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Stream
