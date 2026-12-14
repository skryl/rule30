import Rule30.RingAdder

/-!
Overflow selects when the tail activates. The marker 110111111
ensures a zero tail in the first scan in the no-overflow case,
then a one tail in the following scan. Both cases launch growth.
-/
namespace Rule30.RingScan.Add
open Carry

variable {p : Program} {n i : Nat} {c : Bool}

private def endState (u : Bool) : Nat → Carry
  | 0 => header u
  | k+1 => (endState u k).next (terminator k)

private def echo (u : Bool) (r : Carry) : Nat → Carry
  | 0 => r
  | k+1 => (echo u r k).next (endState u (k+1)).bit

private theorem check (u : Bool) (r : Carry) :
    (endState u 3).bit=u ∧ endState u 9=header (!u) ∧ echo false r 9=hot := by
  cases u <;> cases r <;> decide

private theorem endRead (p : Program) (n : Nat) (c : Bool) (k : Nat) :
    state (seed p n c) (index n+k)=endState (carry p c n) k ∧
    state (scan (seed p n c)) (index n+k)=
      echo (carry p c n) (state (scan (seed p n c)) (index n)) k := by
  induction k with
  | zero => exact ⟨entry _ _ _ _ (Nat.le_refl _),rfl⟩
  | succ k ih =>
    rw [← Nat.add_assoc,state,state,ih.1,ih.2,last,scan,
      show index n+k+1=index n+(k+1) by omega]
    have q : state (seed p n c) (index n+(k+1))=endState (carry p c n) (k+1) := by
      rw [← Nat.add_assoc,state,ih.1,last]
      rfl
    rw [q]
    exact ⟨rfl,rfl⟩

private theorem stay (x : Tape) (j : Nat) (b : Bool)
    (tail : ∀ i≥j,x i=false) (key : state x j=header (!b)) :
    ∀ i≥j,scan x i=b := by
  have a (k : Nat) : state x (j+k)=header (!b) := by
    induction k with
    | zero => exact key
    | succ k ih =>
      rw [← Nat.add_assoc,state,ih,tail _ (by omega)]
      cases b <;> rfl
  intro i hi
  rw [scan,show i+1=j+(i+1-j) by omega,a]
  cases b <;> rfl

theorem final_bit (p : Program) (n : Nat) (c : Bool) :
    scan (seed p n c) (mark n)=carry p c n := by
  rw [scan,mark,(endRead p n c 3).1]
  exact (check _ cold).1

theorem tail (p : Program) (n : Nat) (c : Bool) :
    ∀ i≥endPos n,scan (seed p n c) i=carry p c n :=
  stay _ _ _ (quiet p n c) ((endRead p n c 9).1.trans (check _ cold).2.1)

theorem delay (h : carry p c n=false) :
    ∀ i≥endPos n,scan (scan (seed p n c)) i=true := by
  have a := (endRead p n c 9).2
  rw [h,(check true _).2.2] at a
  exact stay _ _ _ (fun i hi => (tail _ _ _ _ hi).trans h) a

def offset (p : Program) (n : Nat) (c : Bool) :=
  if carry p c n then 0 else 1

def source (p : Program) (n : Nat) (c : Bool) : Source where
  body := passes (seed p n c) (offset p n c)
  cut := endPos n
  quiet := by
    intro i hi
    unfold offset
    cases h : carry p c n
    · exact (tail p n c i hi).trans h
    exact quiet _ _ _ _ hi
  live := by
    intro i hi
    unfold offset
    cases h : carry p c n
    · exact delay h i hi
    exact (tail p n c i hi).trans h

theorem continuation (p : Program) (n : Nat) (c : Bool) (r : Nat) :
    (source p n c).tape r = passes (seed p n c) (offset p n c+(2+r)) :=
  (passes_add _ _ _).symm

theorem permanent {p q : Program} {a b : Bool}
    (diff : carry p a n≠carry q b n) (r : Nat) :
    ¬Equal (passes (seed p n a) (1+r)) (passes (seed q n b) (1+r)) := by
  intro e
  have z := e.steps r
  rw [passes_add,passes_add,cancel,cancel] at z
  obtain ⟨i,h⟩ := z
  exact diff (((tail p n a (i+endPos n) (by omega)).symm.trans
    (h _ (by omega))).trans (tail q n b _ (by omega)))

end Rule30.RingScan.Add
