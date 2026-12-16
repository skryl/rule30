import Rule30.DoubleRelayBobbinWeaveFull

/-! Leading zeros are invisible to this instruction stream. The
distance from the first one to the right end grows strictly on
every nonzero input. Repeated entire futures would give equal
distances by the finite observation theorem after left padding. -/
namespace Rule30.DoubleRelay.Bobbin.Weave.Prefix
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

def width : Word → Nat
  | [] => 0
  | false::v => width v
  | true::v => v.length+1

def pad (n : Nat) (u : Word) := List.replicate n false++u

theorem pad_succ (n : Nat) (u : Word) : pad (n+1) u=false::pad n u := by
  rw [pad,List.replicate_succ,pad];rfl

theorem pad_width (n : Nat) (u : Word) : width (pad n u)=width u := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pad_succ,width,ih]

theorem pad_parity (n : Nat) (u : Word) :
    parity false (pad n u)=parity false u := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pad_succ,parity];exact ih

theorem pad_stretch (p : Bool) (n : Nat) (u : Word) :
    stretch p (prefixes false (pad n u))=pad (scale p*n) (stretch p (prefixes false u)) := by
  induction n with
  | zero => rw [Nat.mul_zero];rfl
  | succ n ih =>
    rw [pad_succ,prefixes,stretch,List.flatMap_cons,←stretch,
      show (false ^^ false)=false from rfl,ih,Nat.mul_succ]
    cases p <;> rfl

theorem pad_control (p : Bool) (u : Word) (n k : Nat) :
    control p (pad n u) k=control p u k := by
  induction k generalizing p u n with
  | zero => rfl
  | succ k ih => rw [tail p (pad n u),tail p u,pad_parity,pad_stretch,ih]

theorem observed_width (p : Bool) (u v : Word)
    (h : ∀j,j<u.length+v.length → control p u (j+1)=control p v (j+1)) : width u=width v := by
  have d := injective p (pad v.length u) (pad u.length v)
    (by simp [pad,Nat.add_comm]) (by
      intro j a
      rw [pad_control,pad_control]
      simp only [pad,List.length_append,List.length_replicate] at a
      exact h _ (by omega))
  rw [←pad_width v.length u,d,pad_width]

theorem width_zero (u : Word) : width u=0 ↔ true∉u := by
  induction u with
  | nil => simp [width]
  | cons b u ih => cases b <;> simp [width,ih]

theorem advanced_width (p : Bool) (u : Word) :
    width (stretch p (prefixes false u))=scale p*width u := by
  induction u with
  | nil => simp [width,prefixes,stretch]
  | cons b u ih =>
    cases b with
    | false =>
      rw [prefixes,stretch,List.flatMap_cons,←stretch]
      cases p <;> exact ih
    | true =>
      have z (w : Word) : width (cell p true++w)=(cell p true++w).length := by cases p <;> rfl
      rw [prefixes,stretch,List.flatMap_cons,show (false ^^ true)=true from rfl,z,List.length_append,←stretch,stretch_length,
        prefixes_length,show (cell p true).length=scale p by cases p <;> rfl,width,Nat.mul_succ,
        Nat.add_comm]

theorem increasing (p : Bool) (u : Word) (d : true∈u) (k : Nat) :
    width (tape p u k)<width (tape p u (k+1)) := by
  have a (j : Nat) : width (tape p u (j+1))=scale (control p u j)*width (tape p u j) := by
    rw [tape,next,action,advanced_width]
  have z (j : Nat) : 0<width (tape p u j) := by
    induction j with
    | zero =>
      change 0<width u
      exact Nat.pos_of_ne_zero (fun e => (width_zero _).mp e d)
    | succ j ih => rw [a];exact Nat.mul_pos (by unfold scale;split <;> decide) ih
  rw [a]
  have h := z k
  unfold scale
  split <;> omega

theorem from_round (p : Bool) (u : Word) (k j : Nat) :
    control p u (k+j)=control (control p u k) (tape p u k) j := by
  rw [control,states,Machine.advance]
  rfl

/-- Two distinct rounds always differ again on some future
instruction. The bound counts the digits on their two tapes. -/
theorem separates (p : Bool) (u : Word) (d : true∈u) (k l : Nat) (a : k<l) :
    ∃j≤(tape p u k).length+(tape p u l).length,control p u (k+j)≠control p u (l+j) := by
  have z : width (tape p u k)<width (tape p u l) := by
    induction l with
    | zero => omega
    | succ l ih =>
      by_cases b : l=k
      · subst l
        exact increasing _ _ d _
      exact Nat.lt_trans (ih (by omega)) (increasing _ _ d _)
  by_cases b : control p u k=control p u l
  · apply Classical.byContradiction
    intro h
    apply Nat.ne_of_lt z
    apply observed_width (control p u l)
    intro j q
    rw [←b,←from_round,b,←from_round]
    exact Classical.byContradiction fun n => h ⟨j+1,by omega,n⟩
  exact ⟨0,Nat.zero_le _,b⟩

theorem aperiodic (p : Bool) (u : Word) (h : true∈u) (n d : Nat) (a : 0<d) :
    ∃j,n≤j ∧ control p u j≠control p u (j+d) := by
  obtain ⟨j,_,q⟩ := separates p u h n (n+d) (by omega)
  exact ⟨n+j,by omega,by rw [show n+j+d=n+d+j by omega];exact q⟩

end Rule30.DoubleRelay.Bobbin.Weave.Prefix
