import Rule30.DoubleLiveRouteGrid

/-!
A horizon-independent return rule. Alternate forward and reversed
layers with a gap. Each move has its own midpoint marker in the gap.
The marker position is independent of the current displacement. A
bounded correction for the label change finishes the timing formula.
-/
namespace Rule30.Two.Grid.Mirror
open Ray (Label Table State)

def rev (t : Nat) := decide (t%2=1)
def pitch (m h : Nat) := 6*layer m h
def rank (h i j : Nat) {m : Nat} (q : Label m) := address h 0 i j q
def offset (L : Nat) (back : Bool) (a : Nat) := if back then 2*(L-1-a) else 2*a
def place (h t i j : Nat) {m : Nat} (q : Label m) :=
  pitch m h*t+offset (layer m h) (rev t) (rank h i j q)
def direction : Edge → Nat
  | none => 3
  | some (d,_) => d

def stride (m h d : Nat) := delta m h 0 (some (d,0))

def mark (m h : Nat) (back : Bool) (d : Nat) :=
  if back then 3*layer m h-1+stride m h d else 5*layer m h-1-stride m h d

def distance (h t i j : Nat) {m : Nat} (q : Label m) (d : Nat) :=
  mark m h (rev t) d-offset (layer m h) (rev t) (rank h i j q)

def twice (k q r : Nat) (back : Bool) := if back then 2*(k+r-q) else 2*(k+q-r)

variable {m h t i j x y : Nat} {s : State m}

theorem flip (t : Nat) : rev (t+1)=(!rev t) := by
  unfold rev
  by_cases b : t%2=1
  · rw [decide_eq_true b,decide_eq_false (by omega)];rfl
  rw [decide_eq_false b,decide_eq_true (by omega)];rfl

theorem large (m h : Nat) :
    0<layer m h ∧ m+1≤layer m h ∧ (m+1)*width h≤layer m h := by
  have u : 0<width h := by unfold width;omega
  have g := Nat.le_mul_of_pos_right (m+1) u
  have f := Nat.le_mul_of_pos_right ((m+1)*width h) u
  unfold layer
  rw [← Nat.mul_assoc];omega

theorem stride_le (m h d : Nat) : stride m h d≤2*layer m h := by
  have g := large m h
  match d with
  | 0 | 1 | 2 | 3 | 4 | _+5 => simp only [stride,delta];omega

theorem mark_gap (m h : Nat) (back : Bool) (d : Nat) :
    2*layer m h≤mark m h back d ∧ mark m h back d<pitch m h := by
  have g := large m h
  have f := stride_le m h d
  unfold mark pitch
  split <;> omega

theorem rank_lt (a : i<width h) (b : j<width h) (q : Label m) :
    rank h i j q<layer m h := by simpa only [rank,Nat.zero_add,Nat.mul_one] using (inside 0 a b q).2

theorem offset_lt {u L : Nat} (a : u<L) (back : Bool) : offset L back u<2*L := by
  unfold offset;split <;> omega

theorem current (t : Nat) (a : i<width h) (b : j<width h) (q : Label m) (d : Nat) :
    0<distance h t i j q d ∧
    place h t i j q+distance h t i j q d=pitch m h*t+mark m h (rev t) d := by
  have g := offset_lt (rank_lt a b q) (rev t)
  have f := mark_gap m h (rev t) d
  unfold place distance;omega

theorem dir_eq (m h q : Nat) (e : Edge) (v : 0<delta m h q e) :
    stride m h (direction e)+destination q e=delta m h q e+q := by
  have g := large m h
  match e with
  | none | some (0,_) | some (1,_) | some (2,_) | some (3,_) | some (4,_) | some (_+5,_) =>
    simp only [stride,direction,destination,delta] at v ⊢
    omega

theorem linear (h t i j : Nat) (q : Label m) :
    address h t i j q=layer m h*t+rank h i j q := by
  simp only [rank,Grid.linear,Nat.mul_zero,Nat.zero_add,← Nat.add_assoc]

theorem timing (c : Cursor h t x y s i j) (l : t<h) (p : Table m) :
    let e := exit p s
    let a := place h t i j s.pc
    let b := place h (t+1) (horizontal i e) (vertical j e) (step p s).pc
    let k := distance h t i j s.pc (direction e)
    0<k ∧ k<twice k s.pc.val (destination s.pc.val e) (rev t) ∧
      a+twice k s.pc.val (destination s.pc.val e) (rev t)=b := by
  obtain ⟨w,u⟩ := c.cap (Nat.le_of_lt l)
  obtain ⟨n,r⟩ := c.next l p
  obtain ⟨w',u'⟩ := n.cap l
  have a := rank_lt w u s.pc
  have b := rank_lt w' u' (step p s).pc
  obtain ⟨f,g⟩ := c.offset l p
  have d := dir_eq m h s.pc.val (exit p s) f
  rw [linear,linear,Nat.mul_succ (layer m h)] at g
  have gap := stride_le m h (direction (exit p s))
  have e := (current t w u s.pc (direction (exit p s))).1
  dsimp only
  refine ⟨e,?_⟩
  unfold place distance mark twice offset
  rw [flip,Nat.mul_succ (pitch m h)]
  unfold pitch
  have s₀ := large m h
  have v := s.pc.isLt
  have y := (step p s).pc.isLt
  cases l' : rev t <;> simp only [Bool.not_true,Bool.not_false,if_true,Bool.false_eq_true,
    if_false] <;> omega

end Rule30.Two.Grid.Mirror
