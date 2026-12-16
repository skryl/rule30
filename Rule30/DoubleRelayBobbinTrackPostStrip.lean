import Rule30.Front
import Rule30.Locality

/-! A vertical Rule 30 trace is a lossless serial presentation of the
initial western strip, one bit per tick, once the east is known. Both
directions are finite algorithms. No assumption on the unseen west. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Resume.Scope
set_option Elab.async false

def trace (x : Row) (d : Int) (t : Nat) := run x t d

/-- After n samples cells j>d−n have been reconstructed. -/
def strip (east : Row) (d : Int) (s : Nat → Bool) : Nat → Row
  | 0 => fun j=>if d<j then east j else false
  | n+1 =>
    let x := strip east d s n
    let b := s n ^^ trace x d n
    fun j=>if j=d-↑n then b else x j

variable {x y z : Row} {a d : Int} {s u : Nat → Bool} {n : Nat}

theorem propagate (e : ∀j>a,x j=y j) (t : Nat) :
    (run x t (a+↑t) ^^ run y t (a+↑t))=(x a ^^ y a) := by
  by_cases f : x a=y a
  · have g : run x t (a+↑t)=run y t (a+↑t) := by
      apply light_cone
      intro j l _
      by_cases h : j=a
      · rwa [h]
      exact e _ (by omega)
    rw [f,g,Bool.xor_self,Bool.xor_self]
  have r := (Rightmost.after ⟨f,e⟩ t).1
  exact (show ∀a b c d : Bool,a≠b → c≠d → (a ^^ b)=(c ^^ d) by decide) _ _ _ _ r f

theorem determines (e : ∀j>d,x j=y j) :
    (∀i<n,trace x d i=trace y d i) ↔ ∀j : Int,d-↑n<j → x j=y j := by
  constructor
  · intro v
    induction n with
    | zero => simpa using e
    | succ n ih =>
      have a := ih (fun i l=>v i (by omega))
      intro j l
      by_cases m : j=d-↑n
      · have b := propagate a n
        have c : run x n d=run y n d := v n (by omega)
        rw [Int.sub_add_cancel,c,Bool.xor_self] at b
        rw [m]
        exact (show ∀p q : Bool,false=(p ^^ q) → p=q by decide) _ _ b
      exact a j (by omega)
  intro v i l
  exact light_cone (fun j k _=>v j (by omega))

theorem boundary (x : Row) (d : Int) (s : Nat → Bool) (n : Nat) :
    (∀j>d,strip x d s n j=x j) ∧ ∀j≤d-↑n,strip x d s n j=false := by
  induction n with
  | zero =>
    exact ⟨fun _ h=>if_pos h,fun _ h=>if_neg (by omega)⟩
  | succ n ih =>
    constructor
    · intro j l
      rw [strip];dsimp only;rw [if_neg (by omega),ih.1 j l]
    intro j l
    rw [strip];dsimp only;rw [if_neg (by omega),ih.2 j (by omega)]

theorem produced (x : Row) (d : Int) (s : Nat → Bool) (n : Nat) :
    ∀i<n,trace (strip x d s n) d i=s i := by
  induction n with
  | zero => omega
  | succ n ih =>
    have a : ∀j>d-↑n,strip x d s (n+1) j=strip x d s n j := by
      intro j l
      rw [strip];dsimp only;rw [if_neg (by omega)]
    intro i l
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl|m
    · have b := propagate a i
      rw [Int.sub_add_cancel] at b
      have c : strip x d s (i+1) (d-↑i)=(s i ^^ trace (strip x d s i) d i) := by
        simp only [strip,if_pos rfl]
      rw [c,(boundary x d s i).2 _ (Int.le_refl _),Bool.xor_false] at b
      exact Bool.xor_left_inj.mp b
    exact ((determines (fun j g=>a j (by omega))).mpr a i m).trans (ih i m)

theorem recovery (e : ∀j>d,x j=y j) (a : ∀i<n,s i=trace x d i) :
    ∀j : Int,d-↑n<j → strip y d s n j=x j := by
  have f : ∀j>d,strip y d s n j=x j :=
    fun j l=>((boundary y d s n).1 j l).trans (e j l).symm
  exact (determines f).mp (fun i l => (produced y d s n i l).trans (a i l))

theorem finite (e : ∀j>d,x j=y j) (a : ∀i<n,s i=u i) :
    strip x d s n=strip y d u n := by
  induction n with
  | zero =>
    funext j
    simp only [strip]
    split
    · exact e j ‹_›
    rfl
  | succ n ih =>
    simp only [strip,ih (fun _ l=>a _ (by omega)),a n (by omega)]

end Rule30.DoubleRelay.Bobbin.Track.Post.Resume.Scope
