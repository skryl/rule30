import Rule30.DrumPitchDuplexTape

/-! Any number of visits on one autonomous Rule 30 orbit. A lamp change starts the same program on the pair with just the designated component toggled. -/
namespace Rule30.DrumPitch.Carry.Duplex
open Packet Plan.Packed
open Recurrent (frame frame_add frame_zero toggle)
open DrumMirror.Rail (Held copies check shift shifted)
open Two.Feedback.Control.Dense (safe)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

variable {x : Row} {u : Data} {p : Policy} {n j k : Nat}

theorem Fresh.entrance (h : Fresh p n j x u) :
    Held x (script (mode p j) n (p (j+1)).1 (select p j)++[]) 20
      (source (mode p j) (turn (lane p j) u)) := h 1

theorem Fresh.left (h : Fresh p n j x u) (i : Int) (hi : i<0) : x i=west p n j i :=
  (h (-i).toNat).tape i (by have z := enough p n j (-i).toNat;omega) hi

theorem Fresh.next (h : Fresh p n j x u) : Fresh p n (j+1) (stepBy x (blocks n)) u := by
  intro m
  have z := h (m+1)
  rw [tape,slot,word] at z
  rw [← nextWord]
  exact ordinary z

theorem Fresh.later (h : Fresh p n j x u) (d : Nat) :
    Fresh p n (j+d) (stepBy x (due n d)) u := by
  induction d with
  | zero => rw [due,Nat.mul_zero,stepBy_zero];exact h
  | succ d ih =>
    rw [due,Nat.mul_succ,stepBy_add,← Nat.add_assoc]
    exact ih.next

theorem Fresh.trial (h : Fresh p n j x u) (l : k≤n) (e : active (mode p j)=true) :
    Fresh p n (j+1) (stepBy (reverse (stepBy x (5*k+4))) (5*(n-k)+5))
      (reverseAt (lane p j) u) := by
  intro m
  have z := h (m+1)
  rw [tape,slot,word] at z
  rw [← nextWord,correction]
  exact altered z l ((lookup ..).trans e)

theorem Fresh.atGroup (h : Fresh p n j x u) (l : k≤n) :
    ∃ys,Held (stepBy x (5*k)) (cmd (which (mode p j) k)++ys) 20
      (source (which (mode p j) k) (turn (lane p j) u)) :=
  ⟨_,before h.entrance l⟩

theorem Fresh.arrival (h : Fresh p n j x u) : x 11=expected p j u := by
  have z := h.entrance
  rw [script,List.append_assoc] at z
  have a := pin z 0 (by decide)
  rw [stepBy_zero] at a
  exact a

theorem Fresh.lamps (h : Fresh p n j x u) (l : k≤n) :
    probe (stepBy x (5*k+2))=false ∧ probe (stepBy x (5*k+4))=expected p j u := by
  obtain ⟨ys,a⟩ := h.atGroup l
  have z := columns a
  rw [(enabledAt ..).1,lookup] at z
  rw [stepBy_add,stepBy_add x]
  exact z

theorem Fresh.pinTrace (h : Fresh p n j x u) (i : Nat) (l : i<5*(n+1)) :
    stepBy x i 11=(decide (i=0) && expected p j u) := by
  obtain ⟨ys,a⟩ := h.atGroup (k:=i/5) (by omega)
  have z := pin a (i%5) (by omega)
  rw [← stepBy_add,show 5*(i/5)+i%5=i by omega,(enabledAt ..).2] at z
  rw [z,expected]
  by_cases e : i=0
  · simp [e]
  by_cases v : i%5=0
  · simp [e,show i/5≠0 by omega]
  simp [e,v]

theorem location (p : Policy) (n : Nat) (u : Data) (tail : Row) (k : Nat) :
    stage (row p n u tail) k=stepBy (base p n u tail) k := by
  funext i
  rw [stage,row,shifted,stepBy,frame]
  congr 1 <;> omega

theorem epoch (p : Policy) (n : Nat) (u : Data) (tail : Row) (j : Nat) :
    Fresh p n j (stage (row p n u tail) (due n j)) u := by
  have a := (ready p n u tail).later j
  rw [Nat.zero_add,← location] at a
  exact a

end Rule30.DrumPitch.Carry.Duplex
