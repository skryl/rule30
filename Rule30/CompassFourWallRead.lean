import Rule30.CompassFourWallMemory

/-!
Canonical encodings of all pairs of registers on a period-seven
left background. The same recurrence and unbounded reading law
as for blank exteriors hold on every installed row.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Four.Counter.Wall
open Ruler

def build (p : Registers) := snap (rank p)

/-- The patch can start at 1+cut. Both exterior words use a
fixed phase relative to their patch boundaries. -/
def cut (p : Registers) := (-1:Int)-512*(rank p:Int)

theorem exterior (p : Registers) (i : Nat) :
    build p (cut p-i)=Watched.wall 0 (-(i:Int)) ∧ build p (54+i)=false := by
  rw [build,cut,snap.left _ _ (by omega),
    show (-1:Int)-512*(rank p:Int)-i+512*(rank p:Int)+1= -↑i by omega]
  exact ⟨rfl,snap.right _ _ (by omega)⟩

theorem build.ready (p : Registers) : Ready (build p) key p.raw := by
  rw [build,splitRank,snap,Nat.mul_add,add]
  have h := (snap.ready (p.high/2)).forever (phase p.raw)
  rw [raw.phase] at h
  exact h

theorem build.next (p : Registers) : frame (build p) 512=build (Counter.next p) := by
  rw [build,build,rank.next,snap,snap,Nat.mul_succ,← add]

theorem forever (p : Registers) (n : Nat) :
    frame (build p) (512*n)=build (states p n) := by
  induction n with
  | zero => rw [Nat.mul_zero,origin,states]
  | succ n ih => rw [Nat.mul_succ,add,ih,build.next,states]

def observe (z : Row) (w : Nat) : Fin 4 × Nat :=
  let s := read z
  (horizontal s,4*high z (phase s) w+low s)

theorem build.observe (p : Registers) (w : Nat) :
    Wall.observe (build p) w=(p.x,p.y%(4*2^w)) := by
  rw [← install.observe]
  simp only [Wall.observe,Counter.observe,(build.ready p).bits,(install.ready p).bits]
  rw [build,install,splitRank,decode,Memory.decode]

theorem recover (p : Registers) (n w : Nat) :
    observe (frame (build p) (512*n)) w=
      ((states p n).x,(states p n).y%(4*2^w)) := by
  rw [forever,build.observe]

theorem observe.locality {z z' : Row} (w : Nat) (h : read z=read z')
    (e : ∀ i<w, z (ray i)=z' (ray i)) : observe z w=observe z' w := by
  simp only [observe,h,Wall.locality _ w e]

def group (n : Nat) := snap (16*n)

theorem group.base : group 0=Wall.base := by
  rw [group,Nat.mul_zero,snap,Nat.mul_zero,origin]

theorem group.input (n : Nat) : group n=build (Counter.input 1 (4*n)) := by
  have e : rank (Counter.input 1 (4*n))=16*n := by
    rw [rank,Counter.input]
    simp only [show 4*n%2=0 by omega]
    have k : place 1 (decide (0=1))=0 := by decide
    rw [k]
    omega
  rw [group,build,e]

theorem group.add (n m : Nat) : frame (group n) (8192*m)=group (n+m) := by
  rw [group,group,Nat.mul_add,snap,snap,Nat.mul_add,Ruler.add,
    show 8192*m=512*(16*m) by omega]

theorem group.edge (i m : Nat) :
    Rightmost (group (2^i*(2*m+1))) Wall.base (ray i) := by
  have h := odd 0 0 i m
  simp only [Nat.zero_add,Nat.add_zero] at h
  rw [← group.base,group,group]
  exact h

theorem group.persistence (n : Nat) : Ready (group n) key start := snap.ready n

theorem group.step (n m : Nat) :
    states (Counter.input 1 (4*n)) (16*m)=Counter.input 1 (4*(n+m)) := by
  rw [show 16*m=8*(2*m) by omega,eight]
  simp [Counter.input,show 4*n%2=0 by omega,show 4*(n+m)%2=0 by omega,
    show 4*n/2+2*m=4*(n+m)/2 by omega]

end Rule30.Rotor.Front.Pair.Compass.Four.Counter.Wall
