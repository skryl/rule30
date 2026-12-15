import Rule30.CompassBellApertureRun

/-!
Place an entire copy of the upper tape farther east. On a periodic
western half-line the shift can be done by prepending one period.
An upstream miss restores the whole intervening strip. No later test
needs to know how many misses have occurred.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Aperture

def pad (T d : Nat) (w : Tape) : Tape := fun i => board T w (↑i-↑d)

def Copies (T d : Nat) := ∀ i : Nat, wall T 0 (i+d)=wall T 0 i

def Begins (T : Nat) (w : Tape) (k : Nat) := Waiting T w k ∧ Test (word T w k)

variable {T d k n : Nat} {w : Tape}

theorem pad_low (T d : Nat) (w : Tape) {i : Nat} (h : i<d) :
    pad T d w i=wall T 0 (d-1-i) := by
  rw [pad,board,if_pos (by omega)]
  congr 1
  omega

theorem pad_high (T d : Nat) (w : Tape) (i : Nat) : pad T d w (d+i)=w i := by
  rw [pad,show (↑(d+i:Nat):Int)-↑d=↑i by omega,upper]

theorem Copies.row (h : Copies T d) (w : Tape) (j : Int) :
    board T (pad T d w) j=board T w (j-↑d) := by
  by_cases a : j<0
  · rw [board,if_pos a,board,if_pos (by omega),show (-1-(j-↑d)).toNat=(-1-j).toNat+d by omega,h]
  rw [board,if_neg a,pad,Int.toNat_of_nonneg (by omega)]

theorem Copies.shift (h : Copies T d) (w : Tape) (t : Nat) (j : Int) :
    run (board T (pad T d w)) t j=run (board T w) t (j-↑d) := by
  induction t generalizing j with
  | zero => exact h.row w j
  | succ t ih =>
    rw [run,run,Rule30.step,Rule30.step,ih,ih,ih,
      show j-1-↑d=j-↑d-1 by omega,show j+1-↑d=j-↑d+1 by omega]

theorem output (T : Nat) (w : Tape) (i : Nat) :
    advance T w i=run (board T w) T i := by
  rw [advance,sweep_at,show (↑i:Int)-↑T+↑T=↑i by omega]

theorem Copies.advance (h : Copies T d) (p : 3≤T) (off : ¬Test w) :
    advance T (pad T d w)=pad T d (advance T w) := by
  funext i
  rw [output,h.shift,restart p off,pad]

theorem Copies.commutes (h : Copies T d) (p : 3≤T) (a : Waiting T w n) :
    word T (pad T d w) n=pad T d (word T w n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [word,ih (fun k l => a k (by omega)),h.advance p (a n (by omega)),word]

theorem Copies.waits (h : Copies T d) (p : 3≤T) (safe : ∀ u, ¬Test (pad T d u))
    (a : Waiting T w k) : Waiting T (pad T d w) k := by
  intro n lo
  rw [h.commutes p (fun i e => a i (by omega))]
  exact safe _

theorem word_add (T : Nat) (w : Tape) (k n : Nat) :
    word T w (k+n)=word T (word T w k) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [←Nat.add_assoc,word,ih,word]

theorem Waiting.append (a : Waiting T w k) (b : Begins T (word T w k) n) :
    Begins T w (k+n) := by
  constructor
  · intro j e
    by_cases h : j<k
    · exact a j h
    rw [show j=k+(j-k) by omega,word_add]
    exact b.1 _ (by omega)
  rw [word_add]
  exact b.2

theorem Begins.first (a : Begins T w k) (p : 3≤T) : First (board T w) (T*k+1) :=
  a.1.first p a.2

theorem earliest (a : ∃ i, Test (word T w i)) : ∃ k, Begins T w k := by
  obtain ⟨i,g⟩ := a
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases h : ∃ k<i, Test (word T w k)
    · obtain ⟨k,l,b⟩ := h
      exact ih k l b
    exact ⟨i,fun k l b => h ⟨k,l,b⟩,g⟩

end Rule30.Rotor.Front.Pair.Compass.Bell.Aperture
