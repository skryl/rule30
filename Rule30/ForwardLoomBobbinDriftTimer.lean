import Rule30.ForwardLoomBobbinDriftBead

/-! Two delayed groups of threes surround the passive payload.
They raise the activation phase from four to one and restore it
to four on the far side. The next sweep releases the target. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Drift
set_option Elab.async false

def frame (j : Nat) (u w v : Tape) := u++encode (2*j) 4 w++v

theorem frame_ok {j : Nat} {u v : Tape} (w : Tape) (a : Wait (2*j) u (shifts 2))
    (b : Wait (2*j) v (shifts 3)) : Wait (2*(j+1)) (frame j u w v) w := by
  have x := Sends.thenRun a (show Sends [4,4] (shifts 2) [1,4] [] from ⟨rfl,rfl⟩)
  have y := Sends.thenRun b (show Sends [1,4] (shifts 3) [4,4] [] from ⟨rfl,rfl⟩)
  have z := (x.join (encode_ok (2*j) 4 w)).join y
  rw [List.nil_append,List.append_nil] at z
  rw [Wait,Nat.mul_succ,flat.add]
  exact z

def guard : Nat → Nat → Tape
  | 0,k => shifts k
  | 1,k => frame 0 (shifts 2) (shifts k) (shifts 3)
  | n+2,k =>
    frame (n/2+1) (guard (n/2+1) 2) (guard (n-n/2) k) (guard (n/2+1) 3)
termination_by n _ => n
decreasing_by all_goals omega

theorem guard_ok (n k : Nat) : Wait (2*n) (guard n k) (shifts k) := by
  induction n using Nat.strongRecOn generalizing k with
  | ind n ih =>
    match n with
    | 0 => rw [guard];exact ⟨rfl,rfl⟩
    | 1 => rw [guard];exact frame_ok (j:=0) _ ⟨rfl,rfl⟩ ⟨rfl,rfl⟩
    | j+2 =>
      have a := ih (j/2+1) (by omega) 2
      have b := ih (j/2+1) (by omega) 3
      have c := ih (j-j/2) (by omega) k
      have d := Sends.thenRun (frame_ok _ a b) c
      rw [guard,Wait,show 2*(j+2)=2*(j/2+1+1)+2*(j-j/2) by omega,flat.add]
      exact d

theorem scale {m n : Nat} (h : 2*m≤n) : 8*m^3≤n^3 := by
  have a := Nat.pow_le_pow_left h 3
  rw [Nat.mul_pow] at a
  exact a

theorem guard_size (n k : Nat) (h : k≤3) :
    (guard n k).length≤13*(max 1 n)^3 := by
  induction n using Nat.strongRecOn generalizing k with
  | ind n ih =>
    match n with
    | 0 =>
      rw [guard,shifts,List.length_replicate]
      exact Nat.le_trans h (by decide)
    | 1 =>
      have d : k=0 ∨ k=1 ∨ k=2 ∨ k=3 := by omega
      rw [guard]
      rcases d with rfl|rfl|rfl|rfl <;> decide +kernel
    | j+2 =>
      have a := ih (j/2+1) (by omega) 2 (by decide)
      have b := ih (j/2+1) (by omega) 3 (by decide)
      have c := ih (j-j/2) (by omega) k h
      have d := encode_size (2*(j/2+1)) 4 (guard (j-j/2) k)
      have f := scale (m:=max 1 (j/2+1)) (n:=max 1 (j+2)) (by omega)
      have g := scale (m:=max 1 (j-j/2)) (n:=max 1 (j+2)) (by omega)
      have z := scale (m:=1) (n:=max 1 (j+2)) (by omega)
      rw [guard,frame,List.length_append,List.length_append]
      omega

def delay (j : Nat) (w : Tape) := frame j (guard j 2) w (guard j 3)

theorem delay_ok (j : Nat) (w : Tape) : Wait (2*(j+1)) (delay j w) w :=
  frame_ok _ (guard_ok j 2) (guard_ok j 3)

theorem delay_size (j : Nat) (w : Tape) :
    (delay j w).length≤26*(max 1 j)^3+5*w.length+4 := by
  have a := guard_size j 2 (by decide)
  have b := guard_size j 3 (by decide)
  have c := encode_size (2*j) 4 w
  rw [delay,frame,List.length_append,List.length_append]
  omega

end Rule30.ForwardLoom.Bobbin.Fifo.Drift
