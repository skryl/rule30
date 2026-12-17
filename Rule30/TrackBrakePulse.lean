import Rule30.Basic

/-! Rule 30 in coordinates translated by one cell per tick to the west.
A bounded prefix in this frame evolves independently of cells east of it. -/
namespace Rule30.TrackBrake

set_option Elab.async false

def view (x : Row) (t : Nat) (j : Int) := run x t (j-t)

theorem tick (x : Row) (t : Nat) (j : Int) :
    view x (t+1) j = localRule (view x t (j-2)) (view x t (j-1)) (view x t j) := by
  unfold view
  rw [run,step]
  congr 2 <;> omega

theorem start (x : Row) : view x 0=x := by funext j;simp [view,run]

theorem again (x : Row) (t u : Nat) :
    view x (t+u)=view (view x t) u := by
  induction u with
  | zero => rw [Nat.add_zero,start]
  | succ u ih =>
    funext j
    rw [← Nat.add_assoc,tick,tick (view x t),ih]

theorem cone {x y : Row} {t : Nat} {a j : Int}
    (e : ∀i,j-2*t≤i → i≤j → x (a+i)=y i) :
    view x t (a+j)=view y t j := by
  induction t generalizing j with
  | zero => rw [start,start];exact e j (by omega) (by omega)
  | succ t ih =>
    rw [tick,tick y,Int.add_sub_assoc,Int.add_sub_assoc]
    rw [(ih (j:=j-2) (fun i l u => e i (by omega) (by omega))),
      (ih (j:=j-1) (fun i l u => e i (by omega) (by omega))),
      (ih (j:=j) (fun i l u => e i (by omega) (by omega)))]

def digit (u : Nat) (j : Int) := if 0≤j then u.testBit j.toNat else false
def word (u : Nat) := (u <<< 2) ^^^ ((u <<< 1) ||| u)
def iterate (u : Nat) : Nat → Nat
  | 0 => u
  | t+1 => iterate (word u) t

def Holds (x : Row) (n u : Nat) := ∀ j : Int,j<n → x j=digit u j

variable {x : Row} {n u : Nat}

theorem shifted (u k : Nat) (j : Int) :
    digit (u <<< k) j=digit u (j-k) := by
  by_cases h : 0≤j
  · rw [digit,if_pos h,Nat.testBit_shiftLeft,digit]
    by_cases p : ↑k≤j
    · rw [decide_eq_true (by omega),Bool.true_and,if_pos (by omega)]
      congr 1;omega
    rw [decide_eq_false (by omega),Bool.false_and,if_neg (by omega)]
  rw [digit,digit,if_neg h,if_neg (by omega)]

theorem Holds.next (e : Holds x n u) : Holds (view x 1) n (word u) := by
  intro j l
  rw [tick,start,e _ (by omega),e _ (by omega),e _ l,word,
    show digit u (j-2)=_ from (shifted u 2 j).symm,
    show digit u (j-1)=_ from (shifted u 1 j).symm]
  unfold localRule digit
  by_cases h : 0≤j
  · simp only [if_pos h,Nat.testBit_xor,Nat.testBit_or]
  simp [h]

theorem Holds.after (e : Holds x n u) (t : Nat) :
    Holds (view x t) n (iterate u t % 2^n) := by
  have full : Holds (view x t) n (iterate u t) := by
    induction t generalizing x u with
    | zero => rw [start];exact e
    | succ t ih =>
      rw [iterate,Nat.add_comm,again]
      exact ih e.next
  intro j l
  rw [full _ l,digit,digit,Nat.testBit_mod_two_pow]
  by_cases h : 0≤j
  · rw [decide_eq_true (by omega),Bool.true_and]
  simp [h]

theorem Holds.read (e : Holds x n u) (i : Nat) (l : i<n) :
    x i=u.testBit i := by
  rw [e _ (by omega),digit,if_pos (by omega)]
  rfl

end Rule30.TrackBrake
