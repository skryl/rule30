import Rule30.QuickIslandsGroveGenerations

/-! Positions of all generated ones in the output of the
shifted pass. The payload is consumed without further appends. -/
namespace Rule30.Quick.Islands.Grove

def cell (w : Data) (i : Nat) := w[i]?.getD .idle
def distance (w : Data) (i : Nat) := (writes (w.take i)).length

variable {w : Data} {i : Nat}

theorem next_length (a : i<w.length) : distance w (i+1)=distance w i+(out (cell w i)).length := by
  have cat (s t : Data) : writes (s++t)=writes s++writes t := by
    induction s with
    | nil => rfl
    | cons b s ih => rw [List.cons_append,writes,ih,writes,List.append_assoc]
  rw [distance,distance,List.take_add_one,cat,List.length_append]
  simp [writes,cell,List.getElem?_eq_getElem a]

theorem order (w : Data) (i j : Nat) (l : i≤j) (u : j≤w.length) :
    distance w i≤distance w j ∧ distance w j≤distance w i+10*(j-i) := by
  induction j with
  | zero => rw [show i=0 by omega];omega
  | succ j ih =>
    by_cases b : i=j+1
    · rw [b];omega
    have a := ih (by omega) (by omega)
    have c : (out (cell w j)).length≤10 := by cases cell w j <;> decide
    rw [next_length u]
    omega

theorem advance (h : i<w.length) (e : cell w i=.test) :
    distance w (i+1)=distance w i+10 := by rw [next_length h,e];rfl

theorem residue (w : Data) (i : Nat) : distance w i%5=0 := by
  have h (s : Data) : (writes s).length%5=0 := by
    induction s with
    | nil => rfl
    | cons a s ih =>
      have g : (out a).length%5=0 := by cases a <;> rfl
      rw [writes,List.length_append]
      omega
  exact h _

theorem positions (w : Data) (j : Nat) :
    (writes w)[j]?=some true ↔ ∃ i<w.length,cell w i=.test ∧ j=distance w i+9 := by
  induction w generalizing j with
  | nil => simp [writes]
  | cons b w ih =>
    have d (k : Nat) : distance (b::w) (k+1)=(out b).length+distance w k := by
      simp [distance,writes]
    have c (k : Nat) : cell (b::w) (k+1)=cell w k := by simp [cell]
    have single (a : Letter) (k : Nat) : (out a)[k]?=some true ↔ a=.test ∧ k=9 := by
      by_cases l : k<10
      · have e (x : Letter) : ∀ i : Fin 10,
            (out x)[i.val]?=some true ↔ x=.test ∧ i.val=9 := by cases x <;> decide +kernel
        exact e a ⟨k,l⟩
      have g : (out a).length≤10 := by cases a <;> decide
      rw [List.getElem?_eq_none (by omega)]
      simp [show k≠9 by omega]
    rw [writes]
    constructor
    · intro h
      by_cases b0 : j<(out b).length
      · rw [List.getElem?_append_left b0,single] at h
        exact ⟨0,by simp,h.1,h.2⟩
      rw [List.getElem?_append_right (by omega),ih] at h
      obtain ⟨k,l,u,e⟩ := h
      exact ⟨k+1,by simpa using l,by rw [c,u],by rw [d];omega⟩
    rintro ⟨k,a,g,e⟩
    cases k with
    | zero =>
      change b=.test at g
      change j=9 at e
      subst b;subst j
      rfl
    | succ k =>
      rw [c] at g
      rw [d] at e
      rw [List.getElem?_append_right (by omega),ih]
      exact ⟨k,by simpa using a,g,by omega⟩

theorem concat (p : Nat) (x y : Tape) :
    generated p (x++y)=generated p x++generated (p+x.length) y := by
  induction x generalizing p with
  | nil => rfl
  | cons b x ih =>
    rw [List.cons_append,generated,ih,generated,List.append_assoc,List.length_cons,
      show p+1+x.length=p+(x.length+1) by omega]

theorem clears (w : Data) (p : Nat) (h : p%5=0) :
    generated p (writes w)=[] := by
  have eq (x : Tape) (r s : Nat) (a : r%10=s%10) : generated r x=generated s x := by
    induction x generalizing r s with
    | nil => rfl
    | cons b x ih =>
      rw [generated,generated,a,ih (r+1) (s+1) (by omega)]
  induction w generalizing p with
  | nil => rfl
  | cons a w ih =>
    have l : (out a).length%5=0 := by cases a <;> rfl
    rw [writes,concat,ih _ (by omega),List.append_nil]
    rcases (show p%10=0 ∨ p%10=5 by omega) with e|e
    · rw [eq _ p 0 e];cases a <;> decide +kernel
    rw [eq _ p 5 e];cases a <;> decide +kernel

end Rule30.Quick.Islands.Grove
