import Rule30.DrumPitchCarryWindow

/-! Physical prefix cuts at the two issue columns. Every five-block group reuses the loaded pair. -/
namespace Rule30.DrumPitch.Carry
open Packet Plan.Packed
open Recurrent (frame frame_add frame_zero toggle)
open DrumMirror.Rail (Held copies check shift shifted)
open Two.Feedback.Control.Dense (safe)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

def stepBy (x : Row) (k : Nat) := frame x (3*k)
def probe (x : Row) := run x 8 11

theorem stepBy_zero (x : Row) : stepBy x 0=x := by rw [stepBy,Nat.mul_zero,frame_zero]

theorem stepBy_add (x : Row) (n k : Nat) : stepBy x (n+k)=stepBy (stepBy x n) k := by
  rw [stepBy,stepBy,stepBy,Nat.mul_add,frame_add]

theorem plain_add (n k : Nat) : plain (n+k)=plain n++plain k := by
  rw [plain,plain,plain,Nat.mul_add]
  induction 3*n with
  | zero => simp
  | succ m ih => rw [Nat.succ_add,List.replicate_succ,List.replicate_succ,List.cons_append,ih]

variable {f q b r t : Bool} {x : Row} {ys : List Nat} {n k : Nat}

theorem group (h : Held x (plain 5++ys) 20 (entry f q b)) :
    Held (stepBy x 5) ys 20 (openLabel q b) := by
  have z := h.pass (safePlain 5) (traverse f q b)
  rw [lengths] at z
  exact z

theorem before (r : Bool) (h : Held x (plain 5++ys) 20 (entry f q b)) :
    Held (stepBy x (col r)) (plain (5-col r)++ys) 20 (label (atLamp r q b)) := by
  have e : plain 5=plain (col r)++plain (5-col r) := by
    rw [← plain_add,show col r+(5-col r)=5 by cases r <;> decide]
  rw [e,List.append_assoc] at h
  have z := h.pass (safePlain _) (reach f q b r)
  rw [lengths] at z
  exact z

theorem read (h : Held x (153202::ys) 20 (label (atLamp r q b))) :
    probe x=bit r q b := by
  have z := ((h.tape.next single).1.append h.data).after (m:=23) 8 (by decide)
  exact (z 22 (by decide)).symm.trans (lit r q b)

theorem rotate (h : Held x (plain (5*(n+1))++ys) 20 (entry f q b)) :
    Held (stepBy x (5*(n+1))) ys 20 (openLabel q b) := by
  induction n generalizing x f with
  | zero => exact group h
  | succ n ih =>
    rw [show 5*(n+1+1)=5+5*(n+1) by omega,plain_add,List.append_assoc] at h
    rw [show 5*(n+1+1)=5+5*(n+1) by omega,stepBy_add]
    exact ih (f:=false) (group h)

theorem waitMore (h : Held x (plain (5*n)++ys) 20 (openLabel q b)) :
    Held (stepBy x (5*n)) ys 20 (openLabel q b) := by
  cases n with
  | zero => rw [Nat.mul_zero,stepBy_zero];exact h
  | succ n => exact rotate (f:=false) h

theorem openAt (l : k≤n) (h : Held x (plain (5*(n+1))++ys) 20 (feed q b)) :
    ∃f,Held (stepBy x (5*k)) (plain 5++(plain (5*(n-k))++ys)) 20 (entry f q b) := by
  cases k with
  | zero =>
    rw [Nat.mul_zero,stepBy_zero,Nat.sub_zero]
    rw [show 5*(n+1)=5+5*n by omega,plain_add,List.append_assoc] at h
    exact ⟨true,h⟩
  | succ k =>
    rw [show 5*(n+1)=5*(k+1)+(5+5*(n-(k+1))) by omega,plain_add,plain_add 5,
      List.append_assoc,List.append_assoc] at h
    exact ⟨false,rotate (f:=true) h⟩

theorem showLamp (l : k≤n) (h : Held x (plain (5*(n+1))++ys) 20 (feed q b)) (r : Bool) :
    probe (stepBy x (5*k+col r))=bit r q b := by
  obtain ⟨f,g⟩ := openAt l h
  rw [stepBy_add]
  have z := before r g
  cases r <;> exact read z

end Rule30.DrumPitch.Carry
