import Rule30.WatchFifteenControl

/-!
An arbitrary number of variable-duration visits in a single orbit.
Total crossing time is determined by the number of visits and the
two endpoint markers. The detector is active throughout.
-/
namespace Rule30.Watched.Control.Fifteen

def index (i : Phase) (n : Nat) : Phase := ⟨(i.val+n)%11,by omega⟩
def turns (i : Phase) (n : Nat) :=
  7*n + 2*(mark (index i n)).toNat - 2*(mark i).toNat
def elapsed (i : Phase) (n : Nat) := 9*turns i n
def after : Phase → Nat → Nat → Nat
  | _,x,0 => x
  | i,x,n+1 => after (advance i) (move i x) n

def seed (d x : Nat) := state 0 (pack d x)

theorem at_zero (i : Phase) : index i 0=i := by
  apply Fin.ext
  simp only [index]
  omega

theorem at_succ (i : Phase) (n : Nat) :
    index i (n+1)=index (advance i) n := by
  apply Fin.ext
  simp only [index,advance]
  omega

theorem elapsed_eq (i : Phase) (n : Nat) :
    elapsed i n+18*(mark i).toNat=63*n+18*(mark (index i n)).toNat := by
  unfold elapsed turns
  cases n
  · rw [at_zero];omega
  have a : (mark i).toNat≤1 := by cases mark i <;> decide
  omega

theorem add_turns (i : Phase) (n : Nat) :
    turns i (n+1)=cost i+turns (advance i) n := by
  have a := elapsed_eq i (n+1)
  have b := elapsed_eq (advance i) n
  rw [at_succ] at a
  have d := (phase_timing i).2.2
  unfold elapsed at a b
  omega

variable {i : Phase} {x : Nat}

theorem Word.drain (h : Word i x) (n k : Nat) :
    Word (index i n) (after i x n) ∧ safe (turns i n) (pack (k+n) x)=true ∧
      go (turns i n) (pack (k+n) x)=pack k (after i x n) := by
  induction n generalizing i x with
  | zero =>
    rw [turns,at_zero,show 7*0+2*(mark i).toNat-2*(mark i).toNat=0 by omega]
    exact ⟨h,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨a,b⟩ := h.step
    obtain ⟨p,q⟩ := shifted a (k+n)
    rw [after,at_succ,add_turns,←Nat.add_assoc,(together _ _ _).1,
      (together _ _ _).2,p,q,Bool.true_and]
    exact ih b

theorem Word.travel (h : Word i x) (n k : Nat) :
    Gap (seed (k+n) x) (elapsed i n) (seed k (after i x n)) := by
  obtain ⟨_,a,b⟩ := h.drain n k
  have t := follow a
  rw [b] at t
  exact t

theorem Word.report (h : Word i x) (d : Nat) :
    First (seed d x) (elapsed i d+offset (index i d)) := by
  have t := h.travel d 0
  rw [Nat.zero_add] at t
  exact t.completes (h.drain d 0).1.end_time

theorem Word.recurs (h : Word i x) (n k : Nat) :
    Gap (seed (k+11*n) x) (693*n) (seed k (after i x (11*n))) ∧
    Word i (after i x (11*n)) := by
  have j : index i (11*n)=i := by
    apply Fin.ext
    simp only [index]
    omega
  have a := (h.drain (11*n) k).1
  have b := elapsed_eq i (11*n)
  rw [j] at a b
  have c := h.travel (11*n) k
  rw [show elapsed i (11*n)=693*n by omega] at c
  exact ⟨c,a⟩

end Rule30.Watched.Control.Fifteen
