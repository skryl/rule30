import Rule30.RingReleaseEdit

/-! Every earlier write pin is exposed again at every later opening.
This also holds for diagnostic substitutions. The same one-site edit
can be postponed arbitrarily many implemented writes, and still has
exactly the advertised effect from then on. -/
namespace Rule30.RingRelease
open RingScan
set_option Elab.async false
set_option maxHeartbeats 1400000

variable {n k j : Nat}

theorem suffix (f : Program) (u : k<n) (j : Nat) (l : j<size (k+1)) :
    passes (board f n) (delay k) (size n-size (k+1)+j)=memory f (k+1) j := by
  have e := later (show k<k+1 by omega)
  rw [intact _ (show k+1≤n from u) (Nat.le_of_lt e),exposed _ _ _ l]

theorem prior (f : Program) (a : j≤k) (i : Nat) (b : i<size (j+1)) :
    memory f (k+1) (size (k+1)-size (j+1)+i)=memory f (j+1) i := by
  induction k with
  | zero => rw [show j=0 by omega,Nat.sub_self,Nat.zero_add,Nat.zero_add]
  | succ k ih =>
    by_cases d : j=k+1
    · rw [d,Nat.sub_self,Nat.zero_add]
    have e := longer (show j+1≤k+1 by omega)
    rw [memory,extent,show width (delay (k+1))+size (k+1)-size (j+1)+i=
      width (delay (k+1))+(size (k+1)-size (j+1)+i) by omega,right,ih (by omega)]

theorem restored (f : Program) (a : j≤k) (u : k<n) :
    run (start f n) (opening n k) (↑(opening n k)-↑(pin n j))=(!(f j).z) := by
  have d := longer (show k+1≤n from u)
  have e := longer (show j+1≤k+1 by omega)
  have b := below (show j<n by omega)
  have c : port (delay j)<size (j+1) := by rw [extent,width,port];omega
  rw [opening_eq _ u _ b,pin,show size n-size (j+1)+port (delay j)=
      size n-size (k+1)+(size (k+1)-size (j+1)+port (delay j)) by omega,
    suffix _ u _ (by omega),prior _ a _ c,memory,left _ _ (by unfold port width;omega),mark]

theorem memoryChange (f : Program) (u : j<n) (v : Bool) (i : Nat) (l : i<size n) :
    memory (inject f j v) n i=if i=pin n j then !v else memory f n i := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    by_cases e : j=n
    · subst j
      rw [←exposed _ _ _ l,←exposed f _ _ l,changed _ u]
    have p := longer (show j+1≤n by omega)
    have atPin : pin (n+1) j=width (delay n)+pin n j := by unfold pin;rw [extent n];omega
    rw [memory,memory,show inject f j v n=f n by rw [inject,if_neg (by omega)],atPin]
    by_cases b : i<width (delay n)
    · rw [left _ _ b,left _ _ b,if_neg (by omega)]
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt b)
    rw [extent n] at l
    rw [right,right,ih (by omega) i (by omega)]
    simp

theorem late (f : Program) (a : j≤k) (u : k<n) (v : Bool) (i : Nat) (li : i<size n) :
    passes (board (inject f j v) n) (delay k) i =
      if i=pin n j then !v else passes (board f n) (delay k) i := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    by_cases e : n=k
    · subst n
      rw [exposed _ _ _ li,exposed f _ _ li,memoryChange _ (by omega) _ _ li]
    have q := later (show k<n by omega)
    have p := longer (show j+1≤n by omega)
    have atPin : pin (n+1) j=width (delay n)+pin n j := by unfold pin;rw [extent n];omega
    rw [board,board,show inject f j v n=f n by rw [inject,if_neg (by omega)],
      release _ _ _ _ (Nat.le_of_lt q),release _ _ _ _ (Nat.le_of_lt q),measure,atPin]
    by_cases l : i<width (delay n)
    · rw [left _ _ l,left _ _ l,if_neg (by omega)]
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt l)
    rw [extent n] at li
    rw [right,right,ih (by omega) i (by omega)]
    simp

end Rule30.RingRelease
