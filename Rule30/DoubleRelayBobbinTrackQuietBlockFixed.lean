import Rule30.DoubleRelayBobbinTrackQuietBlockRow

/-! An arbitrarily sparse observer can use four calibrated sites in
one snapshot. Repeating at the same command does not require rereading
the previous probes. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Block
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

theorem seek_le (f : Nat → Bool) (n : Nat) : seek f n≤n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => rw [seek];split <;> omega

theorem ceiling (j n : Nat) : base j n≤2*2^(j+3*n) := by
  induction n with
  | zero => rw [base,Nat.pow_succ',Nat.mul_zero,Nat.add_zero];exact Nat.le_refl _
  | succ n ih =>
    have l := Nat.mul_le_mul_left (2^(j+3*n))
      (seek_le (phase (j+3*n) (base j n)) 12)
    rw [base,tune,show j+3*(n+1)=j+3*n+3 by omega,Nat.pow_add 2 (j+3*n) 3]
    omega

theorem ordered (p : CTS.Program) (m : Nat) (x : Row) (k n r u : Nat)
    (b : 2≤r) (l : r≤u) :
    whenAt k n r (hands p m x k)<whenAt (k+1) n u (hands p m x (k+1)) := by
  have a := ceiling (k+1) n
  have g := floor (k+1+1) n
  have d := Nat.mul_le_mul_left (2^(k+1+3*n)) b
  have e := Nat.mul_le_mul_left (2^(k+1+3*n)) l
  have f : (hands p m x k).elapsed≤(hands p m x (k+1)).elapsed := by
    rw [hands,advance]
    dsimp only
    omega
  rw [whenAt,whenAt,ref,ref,show k+1+1+3*n=k+1+3*n+1 by omega,
    Nat.pow_succ 2 (k+1+3*n),Nat.mul_right_comm _ 2 u,Nat.pow_succ 2 k]
  rw [Nat.pow_succ,Nat.pow_succ,Nat.pow_succ] at g
  have := Nat.two_pow_pos k
  omega

def Seen (p : CTS.Program) (x : Row) (keep : Nat → Prop) (r : Nat → Nat) :=
  ∃z,Left x z ∧ ∃i,keep i ∧ Sample p (size z) x (4*i+2) 4 (r i)

variable {P : Word} {keep : Nat → Prop}

theorem seen (hP : P≠[]) (w : Word) (f : Unbounded keep) (r : Nat → Nat) :
    Seen (Shape.table P) (board (Weave.input w)) keep r ↔
      Weave.Stops (machine P).compile (false,w) := by
  constructor
  · rintro ⟨z,l,i,_,e⟩
    rw [size_from_edge l,four hP w (by omega)] at e
    exact ⟨_,e⟩
  rintro ⟨k,h⟩
  obtain ⟨i,l,b⟩ := f k
  refine ⟨_,left _,i,b,?_⟩
  rw [size_from_edge (left (Weave.input w)),four hP w (by omega),
    show 4*i+2+6=k+(4*i+8-k) by omega,Code.plus]
  exact Timing.sticky h _

variable {n : Nat} (p : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n))

theorem fixed (f : Unbounded keep) (r : Nat → Nat) :
    Seen Fixed.source (board (Fixed.input p s)) keep r ↔ Halts (Two.step p) (Two.stopped p) s :=
  (seen Fixed.nonempty (Fixed.raw p s) f r).trans (Fixed.correct p s)

theorem script (f : Unbounded keep) (r : Nat → Nat) :
    Seen Script.source (board (Script.input p s)) keep r ↔ Halts (Two.step p) (Two.stopped p) s :=
  (seen (List.length_pos_iff.mp (Script.alphabet.program_pos Script.machine))
    (Script.word p s) f r).trans (Script.fixed p s)

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Block
