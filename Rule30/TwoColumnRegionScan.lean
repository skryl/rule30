import Rule30.TwoColumnRegionStop

/-! A single traversal produces a list of jobs and a final
frontier. An empty frontier certifies this finite installation. -/
namespace Rule30.Two.Column.Path.Sheet
open Reach
open Ray (Table Label State)
variable {m : Nat} {p : Table m} {s : State m} {h b i j d n t : Nat}
open Paths (Path Atom Place beginAt)
variable {q : Label m} {free : Mask m} {w : Path m}

abbrev Lists (m : Nat) := List (List (Path m))

def sweep (p : Table m) (q : Label m) (b : Nat) :
    Nat → List (Path m) → Lists m × List (Path m)
  | 0,L => ([],L)
  | n+1,L =>
    let r := sweep p q b n (advance p q b L)
    (outputs p q L::r.1,r.2)

def scan (p : Table m) (q : Label m) (b d : Nat) :=
  sweep p q b d (initial p (fixed m) q b)

theorem sweep_eq (p : Table m) (q : Label m) (b i d : Nat) :
    sweep p q b d (front p (fixed m) q b i)=
      (collect p (fixed m) q b d (front p (fixed m) q b i),
        front p (fixed m) q b (i+d)) := by
  induction d generalizing i with
  | zero => rfl
  | succ d ih =>
    rw [sweep,advance_eq,←front,ih,outputs_eq,collect,selected,←front]
    simp [Nat.add_right_comm,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem scan_eq (p : Table m) (q : Label m) (b d : Nat) :
    scan p q b d=(compile p (fixed m) q b d,front p (fixed m) q b d) := by
  simpa only [scan,compile,front,Nat.zero_add] using sweep_eq p q b 0 d

def fill (z : Lists m) (p : Table m) (s : State m) (h : Nat) :=
  (z[h]?.getD []).map (trial p s)

def generate (p : Table m) (s : State m) (z : Lists m) :=
  Six.Gate.text (stack (fill z p s) z.length)

theorem computed (p : Table m) (s : State m) (b d : Nat) :
    generate p s (scan p s.pc b d).1=data (deck p (fixed m) s b) d := by
  rw [scan_eq,generate]
  simp only [size]
  have e : stack (fill (compile p (fixed m) s.pc b d) p s) d=
      stack (deck p (fixed m) s b) d := by
    apply stack_eq
    intro i l
    rw [fill,entry _ _ _ _ _ _ l];rfl
  rw [e]
  rfl

theorem verified (v : covers s b) (g : (scan p s.pc b d).2=[]) :
    (simulation p).Rel s (Stream.encode.row (generate p s (scan p s.pc b d).1)) := by
  rw [computed]
  rw [scan_eq] at g
  exact launch (exhausted g v)

end Rule30.Two.Column.Path.Sheet
