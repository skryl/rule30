import Rule30.TwinRelaySymbol

namespace Rule30.Twin.Loop
open RingScan RingScan.Carry

theorem moves (x : Tape) (i : Nat) : track x (i+1)=joint (track x i) (x i) := by
  unfold track
  rw [state,state,state,scan,scan,state,state,scan,state]
  rfl

theorem movement (x f : Tape) (i k : Nat) (q : Triple) (h : track x i=q)
    (w : ∀ j<k,x (i+j)=f j) : track x (i+k)=walks q f k := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [← Nat.add_assoc,moves,ih (fun _ e => w _ (by omega)),w k (by omega),walks]

theorem first_block {x y : Tape} {i j : Nat} (a : track x i=track y j)
    (k : Nat) (w : ∀ r<k,x (i+r)=y (j+r)) : track x (i+k)=track y (j+k) :=
  (movement x (drop y j) i k _ a w).trans
    (movement y (drop y j) j k _ rfl (fun _ _ => rfl)).symm

theorem last_bit (x : Tape) (j : Nat) :
    passes x 3 j=(track x (j+1)).z.bit := rfl

theorem previous_bit (x : Tape) (j : Nat) :
    passes x 2 j=(track x (j+1)).y.bit := rfl

theorem marked_bit (x : Tape) (j : Nat) :
    passes x 1 j=(track x (j+1)).x.bit := rfl

variable {x y : Tape} {v : Bool} {i : Nat}

theorem send (h : track x i=ready v) (w : ∀ j<25,x (i+j)=key j) :
    track x (i+25)=ready v ∧ ∀ j<25,passes x 3 (i+j)=label v j := by
  refine ⟨(movement x key i 25 _ h w).trans (base v),?_⟩
  intro j e
  rw [last_bit,Nat.add_assoc,movement x key i _ _ h (fun _ g => w _ (by omega)),emits _ _ e]

end Rule30.Twin.Loop
