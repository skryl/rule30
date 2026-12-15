import Rule30.TwoReachRaceTimedAdd

/-!
A computable elapsed-operation register below any returning upper
strip. Initialize one extra ray, then blank the rest of the lower
half-line. This gives an explicit search bound on every binary tap.
The bound uses the exact leading ray of the extra one.
-/
namespace Rule30.Two.Reach.Race.Tally
open Ruler (frame)
open Rotor.Front.Pair.Compass.DoubleTape (Returns)
open Transit.Front (Rays)

def base (x : Row) (j : Int) : Row :=
  fun i => if i<j then decide (i=j-1) else x i

def edge (j : Int) (t : Nat) := j-1-2*t

def First (x : Row) (j : Int) := x j=true ∧ ∀ i<j, x i=false

theorem First.next {x : Row} {j : Int} (h : First x j) : First (frame x 1) (j-2) := by
  constructor
  · rw [Rotor.tick,h.2 _ (by omega),h.2 _ (by omega),Int.sub_add_cancel,h.1];rfl
  intro i hi
  rw [Rotor.tick,h.2 _ (by omega),h.2 _ (by omega),h.2 _ (by omega)];rfl

theorem advance (x : Row) (j : Int) (t : Nat) :
    First (frame (base x j) t) (edge j t) := by
  induction t with
  | zero =>
    rw [Ruler.origin,show edge j 0=j-1 by unfold edge;omega]
    exact ⟨by rw [base,if_pos (by omega),decide_eq_true rfl],
      fun i h => by rw [base,if_pos (by omega),decide_eq_false (by omega)]⟩
  | succ t ih =>
    rw [Ruler.add,show edge j (t+1)=edge j t-2 by unfold edge;omega]
    exact ih.next

def search (x y : Row) (i : Int) : Nat → Int
  | 0 => i
  | n+1 => if x (i+n+1)=y (i+n+1) then search x y i n else i+n+1

theorem found {x y : Row} {i : Int} (a : x i≠y i) (n : Nat)
    (h : ∀ j, i+n<j → x j=y j) :
    i≤search x y i n ∧ search x y i n≤i+n ∧ Rightmost x y (search x y i n) := by
  induction n with
  | zero =>
    rw [search]
    simp only [Int.natCast_zero,Int.add_zero] at h ⊢
    exact ⟨by omega,by omega,a,h⟩
  | succ n ih =>
    rw [search]
    split
    next e =>
      obtain ⟨l,u,p⟩ := ih (fun j hj => by
        by_cases eq : j=i+n+1
        · rw [eq,e]
        exact h j (by omega))
      exact ⟨l,by omega,p⟩
    next e => exact ⟨by omega,by omega,e,fun j hj => h _ (by omega)⟩

def ray (x : Row) (j : Int) (gap p d : Nat) :=
  let t := p*2^d
  search (frame (base x (j-gap)) t) (base x (j-gap)) (edge (j-gap) t) (gap+2*t)

variable {x : Row} {j : Int} {p : Nat}

theorem same (x : Row) (j : Int) (i : Int) (h : j≤i) : base x j i=x i := if_neg (by omega)

theorem upper (h : Returns x j p) (gap b : Nat) (i : Int) (hi : j≤i) :
    frame (base x (j-gap)) (p*b) i=x i := by
  rw [Ruler.same (same x (j-gap)) _ _ (by omega)]
  exact (h.repeatAt b 0 i hi).trans (congrFun (Ruler.origin x) i)

theorem range (h : Returns x j p) (gap : Nat) (pos : 0<p) (d : Nat) :
    edge (j-gap) (p*2^d)≤ray x j gap p d ∧ ray x j gap p d<j ∧
      Rightmost (frame (base x (j-gap)) (p*2^d)) (base x (j-gap)) (ray x j gap p d) := by
  let t := p*2^d
  let k := j-gap
  have l : 0<t := Nat.mul_pos pos (Nat.two_pow_pos _)
  have a : frame (base x k) t (edge k t)≠base x k (edge k t) := by
    rw [(advance x k t).1,base,if_pos (by unfold edge;omega),decide_eq_false (by unfold edge;omega)]
    decide
  obtain ⟨b,c,g⟩ := found a (gap+2*t) (fun i hi => by
    have lo : j≤i := by unfold edge k at hi;omega
    exact (upper h gap (2^d) i lo).trans (same x k i (by unfold k;omega)).symm)
  exact ⟨b,Int.lt_of_le_of_lt c (by unfold edge k;omega),g⟩

theorem rays (h : Returns x j p) (gap : Nat) (pos : 0<p) :
    Rays (base x (j-gap)) p (ray x j gap p) :=
  fun d => (range h gap pos d).2.2

end Rule30.Two.Reach.Race.Tally
