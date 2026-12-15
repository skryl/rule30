import Rule30.TwoRayClock

/-!
Finding the data sites while time increases. Start at the ray just
left of the last known one. A probe remembers one bit for a delay
of 2^(i+2). Equality moves the probe one site left in the moving
frame. The first difference identifies ray i+2. No comparison of
whole rows, initial address list, or backward jump is needed.
-/
namespace Rule30.Two.Ray.Hunt
open Arithmetic
open Transit.Post (marker ray rays)
open Stream (ref trial matchBit)

def depth (i : Nat) := (14-ray i).toNat
def gap (i : Nat) := depth (i+2)-depth (i+1)

theorem coord (i : Nat) : ray i=14-↑(depth i) := by
  have := Transit.Post.below i
  unfold depth
  omega

theorem deeper (i : Nat) : depth i<depth (i+1) := by
  have h := rays.lower i
  rw [coord (i+1),coord i] at h
  omega

theorem width (i : Nat) : 0<gap i ∧ depth (i+1)+gap i=depth (i+2) := by
  have : depth (i+1)<depth (i+2) := deeper (i+1)
  unfold gap
  omega

def unit (i : Nat) := 16*2^i

/-- These dates describe the live procedure. Only the preceding depth
is needed to start a search. -/
def start (t i : Nat) := t+unit i*(depth (i+1)+1)
def probe (t i k : Nat) := start t i+unit i*k
def site (i k : Nat) := ray (i+1)-1-↑k
def check (t i k : Nat) :=
  bank (probe t i k) (site i k) != bank (probe t i k+2^(i+2)) (site i k)

def source (t i : Nat) := probe t i (gap i)
def candidate (t : Nat) (w : Tape) (i : Nat) :=
  source t i+1+sync (t+1) w i

theorem checked (t i k : Nat) (a : k<gap i) :
    check t i k=true ↔ k+1=gap i := by
  have h := rays.shift (i+2) (probe t i k)
  rw [Nat.one_mul] at h
  have b := (width i).2
  rw [check,bne_iff_ne]
  by_cases e : k+1=gap i
  · rw [show site i k=ray (i+2) by unfold site;rw [coord,coord (i+2)];omega]
    exact iff_of_true (Ne.symm h.1) e
  have l : ray (i+2)<site i k := by unfold site;rw [coord,coord (i+1)];omega
  exact iff_of_false (fun v => v (h.2 _ l).symm) e

theorem found (i : Nat) : site i (gap i-1)=ray (i+2) := by
  obtain ⟨a,b⟩ := width i
  unfold site
  rw [coord,coord (i+2)]
  omega

theorem spacing (t i k : Nat) (l : k<gap i) :
    probe t i k<probe t i k+2^(i+2) ∧ probe t i k+2^(i+2)<probe t i (k+1) ∧
    probe t i (k+1)≤source t i := by
  have a := Nat.mul_le_mul_left (unit i) (show k+1≤gap i by omega)
  unfold source probe
  rw [Nat.mul_succ,Nat.pow_add]
  rw [Nat.mul_succ] at a
  have := Nat.two_pow_pos i
  unfold unit at *
  omega

theorem source_eq (t i : Nat) : source t i=t+unit i*(depth (i+2)+1) := by
  rw [source,probe,start,Nat.add_assoc,← Nat.mul_add]
  have := (width i).2
  rw [show depth (i+1)+1+gap i=depth (i+2)+1 by omega]

theorem first_search (t : Nat) : start t 0=t+64 := by
  rw [start,depth,Transit.Post.base.2.1]
  rfl

theorem next_search (t i : Nat) :
    start t (i+1)=source t i+(source t i-t) := by
  rw [source_eq,start,unit,unit,Nat.pow_succ,
    show 16*(2^i*2)=16*2^i+16*2^i by omega,Nat.add_mul,Nat.add_sub_cancel_left,
    ← Nat.add_assoc]

theorem times (t : Nat) (w : Tape) (i : Nat) :
    t+14<start t i ∧ start t i<source t i ∧ source t i<candidate t w i ∧
    candidate t w i+2^i<start t (i+1) := by
  have a := Nat.two_pow_pos i
  have b : 16*2^i≤unit i*(depth (i+1)+1) := Nat.le_mul_of_pos_right _ (by omega)
  have c := (lock (t+1) w i).1
  have d := Nat.mul_pos (show 0<unit i by unfold unit;omega) (width i).1
  rw [candidate,next_search,source,probe,start]
  omega

/-- The stream clock can pause for these searches without changing
either the input probe or the candidate bit. -/
theorem same (t i j : Nat) (a : j≤i+2) :
    raw (bank (source t i)) j=raw (bank (ref t i)) j := by
  rw [source_eq,unit,Nat.mul_succ,← Nat.add_assoc,ref]
  have h := rays.right (i+4) (t+16*2^i) (depth (i+2))
    (rays.earlier (show j<i+4 by omega))
  rw [Nat.one_mul,Nat.pow_add,Nat.mul_comm (2^i)] at h
  rw [show t+16*2^i*depth (i+2)+16*2^i=t+16*2^i+16*2^i*depth (i+2) by omega]
  exact h

theorem same_trial (t : Nat) (w : Tape) (i j : Nat) (a : j≤i) :
    raw (bank (candidate t w i)) j=raw (bank (trial t w i)) j := by
  have e := same (t+1+sync (t+1) w i) i j (by omega)
  rw [source_eq,ref] at e
  rw [candidate,source_eq,trial,ref]
  unfold unit at *
  rw [show t+16*2^i*(depth (i+2)+1)+1+sync (t+1) w i=
    t+1+sync (t+1) w i+16*2^i*(depth (i+2)+1) by omega,
    show t+16*2^i+1+sync (t+1) w i=t+1+sync (t+1) w i+16*2^i by omega]
  exact e

end Rule30.Two.Ray.Hunt
