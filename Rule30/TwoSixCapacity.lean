import Rule30.TwoSixDiagonal
import Rule30.DiagonalSweep

/-!
Restriction on exact implementations of the digit sweep by Rule 30's
diagonal transducer. A fixed-point word restored after a positive
shift is determined by a finite prefix, even with arbitrary discarded
digits. This also bounds implementations allowed to choose between
finitely many shifts and durations.
-/
namespace Rule30.Two.Six.Capacity
open Diagonal

def Same (n : Nat) (u v : Tape) := ∀ i<n, u i=v i

theorem reverse {n : Nat} {u v : Tape} (h : Same n u v) : Same n (undo u) (undo v) := by
  intro i l
  cases i with
  | zero => rw [undo,undo,h _ l]
  | succ k => rw [undo,undo,h _ l,h _ (by omega)]

theorem reflect {n t : Nat} {u v : Tape} (h : Same n (powers u t) (powers v t)) :
    Same n u v := by
  induction t with
  | zero => exact h
  | succ t ih =>
    have a := reverse h
    rw [powers,powers,(inverse _).1,(inverse _).1] at a
    exact ih a

def Return (x : Tape) (t d : Nat) := ∀ i, powers x t (d+i)=x i

theorem unique {t d : Nat} {u v : Tape} (p : 0<d) (a : Return u t d) (b : Return v t d)
    (h : Same d u v) : u=v := by
  funext j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases l : j<d
    · exact h _ l
    have e : Same (j+1) (powers u t) (powers v t) := by
      intro i z
      by_cases m : i<d
      · have f : ∀ k, Same d (powers u k) (powers v k) := by
          intro k
          induction k with
          | zero => exact h
          | succ k prev =>
            intro r s
            rw [powers,powers]
            induction r with
            | zero => rw [turn,turn,prev _ s]
            | succ r hr => rw [turn,turn,prev _ s,hr (by omega)]
        exact f t _ m
      rw [show i=d+(i-d) by omega,a,b]
      exact ih _ (by omega)
    exact reflect e _ (by omega)

def rank (x : Tape) : Nat → Nat
  | 0 => 0
  | n+1 => 4*rank x n+value (x n)

theorem small (a : Digit) : value a<4 := by
  rcases a with ⟨x,y⟩
  cases x <;> cases y <;> decide

theorem value_inj (a b : Digit) : value a=value b → a=b := by
  rcases a with ⟨x,y⟩
  rcases b with ⟨u,v⟩
  cases x <;> cases y <;> cases u <;> cases v <;> decide

theorem size (x : Tape) (n : Nat) : rank x n<4^n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    have h := small
    have := h (x n)
    rw [rank,Nat.pow_succ];omega

theorem read {u v : Tape} {n : Nat} (e : rank u n=rank v n) : Same n u v := by
  induction n with
  | zero => intro i b;omega
  | succ n ih =>
    rw [rank,rank] at e
    have h := small
    have a := h (u n)
    have b := h (v n)
    intro j l
    by_cases d : j=n
    · subst j
      have inj := value_inj
      exact inj _ _ (by omega)
    exact ih (by omega) j (by omega)

theorem bounded (t d : Nat) (p : 0<d) (f : Nat → Tape) (r : ∀ x, Return (f x) t d) :
    ∃ i j, i<j ∧ j≤4^d ∧ f i=f j := by
  obtain ⟨i,j,l,u,h⟩ := Cascade.duplicate (4^d) (fun x => rank (f x) d) (fun x => size _ d)
  exact ⟨i,j,l,u,unique p (r i) (r j) (read h)⟩

end Rule30.Two.Six.Capacity
