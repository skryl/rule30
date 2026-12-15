import Rule30.DoubleLiveRouteGate

/-!
A programmable comparison on two independent finite unary streams.
Each unary depth n contributes nine slots. With X,X' denoting the
current and following X beads and Y,Y' the corresponding Y beads,

    X   X'  X·lt     X   X'  X·eq     X'  0   X·gt
    Y'  0   Y        Y   Y'  Y        Y   Y'  Y

The program may vary with n. The X stream uses no Y information and
the Y stream uses no X or program information. The third bead in each
test is a copy of one program bit inside X's unary extent. A single
literal detector recognizes exactly one enabled comparison.
-/
namespace Rule30.Double.Live.Route

abbrev Program := Nat → Ordering → Bool

def bias : Ordering → Nat
  | .lt => 0
  | .eq => 3
  | .gt => 6

/-- The predicted tick is used only to state the theorem. -/
def date (x y : Nat) := 64*(9*min x y + bias (compare x y))+59

def trainX (p : Program) (x : Nat) : Train := fun k =>
  let n := k/9
  let a := unary x n
  let d := unary x (n+1)
  match k%9 with
  | 0 | 3 => a
  | 1 | 4 | 6 => d
  | 2 => a && p n .lt
  | 5 => a && p n .eq
  | 8 => a && p n .gt
  | _ => false

def trainY (y : Nat) : Train := fun k =>
  let n := k/9
  match k%9 with
  | 0 | 4 | 7 => unary y (n+1)
  | 1 => false
  | _ => unary y n

theorem stopX (p : Program) (x : Nat) : Ends (trainX p x) (9*(x+1)) := by
  intro k l
  have a : unary x (k/9)=false := decide_eq_false (by omega)
  have d : unary x (k/9+1)=false := decide_eq_false (by omega)
  simp only [trainX,a,d,Bool.false_and]
  split <;> rfl

theorem stopY (y : Nat) : Ends (trainY y) (9*(y+1)) := by
  intro k l
  have a : unary y (k/9)=false := decide_eq_false (by omega)
  have d : unary y (k/9+1)=false := decide_eq_false (by omega)
  simp only [trainY,a,d]
  split <;> rfl

def job (p : Program) (x y w : Nat) : Job :=
  ⟨trainX p x,trainY y,9*(x+y+1),w,
    fun k l => stopX p x k (by omega),fun k l => stopY y k (by omega)⟩

theorem frame (p : Program) (x y n k : Nat) (l : k<9) :
    matchAt (trainX p x) (trainY y) (9*n+k) ↔
      (k=0 ∧ n=x ∧ x<y ∧ p n .lt=true) ∨
      (k=3 ∧ n=x ∧ x=y ∧ p n .eq=true) ∨
      (k=6 ∧ n=y ∧ y<x ∧ p n .gt=true) := by
  rcases show k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 by omega with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [matchAt,trainX,trainY,Nat.add_assoc,Nat.mul_add_div (m:=9) (by decide),
      Nat.mul_add_mod,unary,← and_assoc]
  all_goals first | omega | exact and_congr (by omega) Iff.rfl

theorem slot (p : Program) (x y k : Nat) :
    matchAt (trainX p x) (trainY y) k ↔
      k=9*min x y+bias (compare x y) ∧ p (min x y) (compare x y)=true := by
  obtain ⟨n,i,l,rfl⟩ : ∃ n i, i<9 ∧ k=9*n+i := ⟨k/9,k%9,by omega,by omega⟩
  rw [frame p x y n i l]
  cases e : compare x y with
  | lt =>
    have a := Nat.compare_eq_lt.mp e
    rw [Nat.min_eq_left (by omega),bias]
    constructor
    · rintro (⟨rfl,rfl,_,q⟩|⟨_,_,_,_⟩|⟨_,_,_,_⟩)
      · exact ⟨rfl,q⟩
      all_goals omega
    rintro ⟨h,r⟩
    exact .inl ⟨by omega,by omega,a,by rwa [show n=x by omega]⟩
  | eq =>
    have a := Nat.compare_eq_eq.mp e
    rw [Nat.min_eq_left (by omega),bias]
    constructor
    · rintro (⟨_,_,_,_⟩|⟨rfl,rfl,_,q⟩|⟨_,_,_,_⟩)
      · omega
      · exact ⟨rfl,q⟩
      omega
    rintro ⟨h,r⟩
    exact .inr (.inl ⟨by omega,by omega,a,by rwa [show n=x by omega]⟩)
  | gt =>
    have a := Nat.compare_eq_gt.mp e
    rw [Nat.min_eq_right (by omega),bias]
    constructor
    · rintro (⟨_,_,_,_⟩|⟨_,_,_,_⟩|⟨rfl,rfl,_,q⟩)
      · omega
      · omega
      exact ⟨rfl,q⟩
    rintro ⟨h,r⟩
    exact .inr (.inr ⟨by omega,by omega,a,by rwa [show n=y by omega]⟩)

/-- All physical ticks on every compatible right exterior. -/
theorem report {z : Row} (p : Program) (x y t : Nat)
    (h : Fits z (trainX p x) (trainY y)) :
    alarm.fires (run z t) ↔ t=date x y ∧ p (min x y) (compare x y)=true := by
  rw [event h]
  simp only [slot,date]
  constructor
  · rintro ⟨n,rfl,rfl,q⟩
    exact ⟨rfl,q⟩
  rintro ⟨rfl,q⟩
  exact ⟨_,rfl,rfl,q⟩

end Rule30.Double.Live.Route
