import Rule30.TransitDegree

/-!
Construct a fixed XOR readout from consecutive samples of a signal.
If its binary difference of order d is constant one, its first d+1
shifts form a basis of all streams of binary degree at most d.
-/
namespace Rule30.Transit.Lag
open Time (Line Degree change diff)

def read : List Bool → Line → Line
  | [], _ => fun _ => false
  | a::w, f => fun t => (a && f t) ^^ read w f (t+1)

/-- Translate a mask on the differences into a mask on the samples. -/
def lift (a : Bool) : List Bool → List Bool
  | [] => [a]
  | b::w => (a ^^ b)::lift b w

theorem lift_length (a : Bool) (w : List Bool) : (lift a w).length=w.length+1 := by
  induction w generalizing a with
  | nil => rfl
  | cons b w ih => simp [lift,ih]

theorem lift_read (a : Bool) (w : List Bool) (f : Line) (t : Nat) :
    read (lift a w) f t = ((a && f t) ^^ read w (change f) t) := by
  induction w generalizing a t with
  | nil => rfl
  | cons b w ih =>
    simp only [lift,read,ih]
    exact (show ∀ a b c d e : Bool, (((a ^^ b) && c) ^^ ((b && d) ^^ e)) =
      ((a && c) ^^ ((b && (d ^^ c)) ^^ e)) by decide) _ _ _ _ _

theorem decompose (w : List Bool) {d : Nat} (len : w.length=d+1) :
    ∃ a v, v.length=d ∧ lift a v=w := by
  induction d generalizing w with
  | zero =>
    cases w with
    | nil => simp at len
    | cons b v =>
      have e : v=[] := by simpa using len
      subst v; exact ⟨b,[],rfl,rfl⟩
  | succ d ih =>
    cases w with
    | nil => simp at len
    | cons b v =>
      obtain ⟨a,u,z,y⟩ := ih v (by simpa using len)
      exact ⟨b ^^ a,a::u,by simp [z],by simp [lift,y,Bool.xor_assoc]⟩

private theorem top_equal {f : Line} {d : Nat} (small : Degree f d) (t : Nat) :
    diff f d t = diff f d 0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have h := small t
    rw [Time.diff,change] at h
    exact ((show ∀ a b : Bool, (a ^^ b)=false → a=b by decide) _ _ h).trans ih

/-- Triangular elimination in the difference basis, returning literal
weights on the d+1 consecutive samples. -/
def solve (f g : Line) : Nat → List Bool
  | 0 => [g 0]
  | d+1 =>
    let a := diff g (d+1) 0
    lift a (solve (change f) (if a then Time.sum g f else g) d)

theorem solve_length (f g : Line) (d : Nat) : (solve f g d).length=d+1 := by
  induction d generalizing f g with
  | zero => rfl
  | succ d ih => rw [solve,lift_length,ih]

theorem correct {f g : Line} {d : Nat} (top : ∀ t, diff f d t=true) (low : Degree g d) :
    read (solve f g d) f=g := by
  induction d generalizing f g with
  | zero =>
    funext t
    have u : f t=true := top t
    have v : g t=g 0 := top_equal low t
    simp [solve,read,u,v]
  | succ d ih =>
    have h : ∀ t, diff (change f) d t=true := fun t => by rw [← Time.diff_one];exact top t
    funext t
    rw [solve,lift_read]
    cases a : diff g (d+1) 0 with
    | false =>
      have b : Degree g d := fun u => (top_equal low u).trans a
      simp [ih h b]
    | true =>
      have b : Degree (Time.sum g f) d := by
        intro u
        rw [Time.diff_sum,top_equal low,a,top];rfl
      simp [ih h b,Time.sum]
      cases f t <;> cases g t <;> rfl

end Rule30.Transit.Lag
