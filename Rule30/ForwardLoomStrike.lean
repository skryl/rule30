import Rule30.ForwardLoomPostingFlight

/-! A length-only reference for a true first marked launch,
including its live tape. Two fixed substitutions on the
unspaced tokens suffice. -/
namespace Rule30.SparseTag.Strike
open Offset (arm pair)
open Depth (Walk)

def U := some true
def D := some false
def triple : Line := [U,D,D]
def front (b : Bool) : Line := if b then [D,D] else [D,D,D]
def side : Nat → Line
  | 0 => []
  | n+1 => triple++side n
def nextLine (m n : Nat) (b : Bool) : Line :=
  front b++(side m++([D]++(side n++[none])))

theorem fourth (m : Nat) :
    Pass 0 (letters (arm m)) 0 (side m) False ∧
    Pass 7 (letters (arm m)) 7 (side m) False := by
  induction m with
  | zero => exact ⟨idle _,idle _⟩
  | succ m ih =>
    have e : letters (arm (m+1))=[U,U,D,D]++letters (arm m) := rfl
    rw [e,side]
    exact ⟨app ((check 0 [U,U,D,D]).iff (by decide +kernel)) ih.1,
      app ((check 7 [U,U,D,D]).iff (by decide +kernel)) ih.2⟩

theorem first (m n : Nat) (b : Bool) :
    Pass 0 (Select.line (Offset.fields m n) b) 0 (nextLine m n b) False := by
  have x : Select.line (Offset.fields m n) b=
      [D,D,some b]++(letters (arm m)++([D]++(letters (arm n)++[U,none]))) := by
    simp [Select.lineEq,Select.lead,Books.tail,Offset.fields,letters,pair,U,D]
  have a : Pass 0 [D,D,some b] 7 (front b) False := by
    cases b
    · exact (check 0 [D,D,D]).iff (by decide +kernel)
    exact (check 0 [D,D,U]).iff (by decide +kernel)
  rw [x,nextLine]
  exact app a (app (fourth m).2 (app (Lift.copies D) (app (fourth n).1 (Lift.pair none))))

def level (s : Bool) : Phase := if s then 7 else 0
def emit (s : Bool) : Line := if s then triple else [D,D]

def output : Nat → Bool → Line
  | 0,_ => []
  | n+1,s => emit s++output n (!s)

def parity : Nat → Bool → Bool
  | 0,s => s
  | n+1,s => parity n (!s)

theorem same (n : Nat) (s : Bool) : parity n (!(parity n s))=(!s) := by
  have u (n : Nat) (s : Bool) : parity n (!s)=(!(parity n s)) := by
    induction n generalizing s with
    | zero => rfl
    | succ n ih => rw [parity,parity,ih]
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [parity,parity,←u,ih]
    simp

theorem thirds (n : Nat) (s : Bool) :
    Pass (level s) (side n) (level (parity n s)) (output n s) False := by
  induction n generalizing s with
  | zero => exact idle _
  | succ n ih =>
    have t : Pass (level s) triple (level (!s)) (emit s) False := by
      cases s
      · exact (check 0 triple).iff (by decide +kernel)
      exact (check 7 triple).iff (by decide +kernel)
    rw [side,output,parity]
    exact app t (ih _)

end Rule30.SparseTag.Strike
