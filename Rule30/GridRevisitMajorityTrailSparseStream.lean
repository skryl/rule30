import Rule30.GridRevisitMajorityTrailSparse

/-!
One independent raw cell per bit. Every gap restores the preceding strip while the new leading disturbance toggles the preceding endpoint. The reporting ray emits all prefix parities in order.
-/
namespace Rule30.Grid.Revisit.Majority.Trail.Sparse
open Ruler (frame)
set_option maxHeartbeats 3500000
set_option maxRecDepth 3500
set_option Elab.async false
variable {x y : Row} {j i : Int} {n d k p t : Nat}

structure Clock where
  gap : Nat → Nat
  law : ∀d,Returns d (gap d)

def standard : Clock := ⟨fun d=>2^(2*d),common⟩

abbrev Data := Nat → Bool
variable {q : Clock} {f g : Data}

def date (q : Clock) : Nat → Nat
  | 0 => 0
  | k+1 => date q k + q.gap (date q k)

def pin (q : Clock) (k : Nat) : Int := 2*↑(date q k)

theorem grows (q : Clock) (k : Nat) : date q k<date q (k+1) := by
  have pos := (q.law (date q k)).1
  rw [date];omega

theorem strict (q : Clock) (a : k<n) : date q k<date q n := by
  induction n with
  | zero => omega
  | succ n ih =>
    have g:=grows q n
    by_cases z : k=n
    · rwa [z]
    exact Nat.lt_trans (ih (by omega)) g

theorem before (q : Clock) (a : k<n) : pin q k<pin q n := by
  have g:=strict q a
  unfold pin;omega

theorem nonnegative (q : Clock) (k : Nat) : 0≤pin q k := by unfold pin;omega

def parity (f : Data) : Nat → Bool
  | 0 => f 0
  | k+1 => parity f k ^^ f (k+1)

def revised (f : Data) (k : Nat) : Data := fun i=>if i=k then f k ^^ f (k+1) else f i

theorem congruent (h : ∀j≤k,f j=g j) : parity f k=parity g k := by
  induction k with
  | zero => exact h 0 (by decide)
  | succ k ih => rw [parity,parity,h _ (Nat.le_refl _),ih (fun j l=>h j (by omega))]

theorem folded (f : Data) (k : Nat) : parity (revised f k) k=parity f (k+1) := by
  cases k with
  | zero => rfl
  | succ k =>
    have t : parity (revised f (k+1)) k=parity f k :=
      congruent (fun j l=>if_neg (by omega))
    rw [parity,parity,parity,t,revised,if_pos rfl,Bool.xor_assoc]

structure Ready (q : Clock) (x : Row) (f : Data) (k : Nat) : Prop where
  raw : ∀i≤k,x (pin q i)=f i
  quiet : ∀i<k,∀j, pin q i<j → j<pin q (i+1) → x j=false

theorem Ready.collapse (h : Ready q x f (k+1)) :
    Ready q (frame x (q.gap (date q k))) (revised f k) k := by
  have law:=q.law (date q k)
  have e : ∀i : Int,2*↑(date q k)<i → i<2*↑(date q k + q.gap (date q k)) → x i=false :=
    h.quiet k (by omega)
  constructor
  · intro i l
    by_cases w : i=k
    · subst i
      have a : pin q k + 2*↑(q.gap (date q k))=pin q (k+1) := by simp [pin,date];omega
      rw [meet law.1 (fun j p b=>h.quiet k (by omega) j p (by omega)),
        a,h.raw k (by omega),h.raw (k+1) (by omega),revised,if_pos rfl]
    rw [reload law e (nonnegative q i) (before q (by omega: i<k)),
      h.raw i (by omega),revised,if_neg w]
  intro i l j a b
  have u:=nonnegative q i
  have r : pin q (i+1)≤pin q k := by
    by_cases z : i+1=k
    · rw [z]; exact Int.le_refl _
    exact Int.le_of_lt (before q (by omega))
  rw [reload law e (by omega) (show j<pin q k by omega),h.quiet i (by omega) _ a b]

theorem Ready.report (h : Ready q x f k) : Rule30.run x (date q k) (date q k)=parity f k := by
  suffices a : frame x (date q k) 0=parity f k by simpa [frame] using a
  induction k generalizing x f with
  | zero =>
    rw [date,Ruler.origin]
    exact h.raw 0 (by decide)
  | succ k ih =>
    rw [date,Nat.add_comm,Ruler.add,ih h.collapse,folded]

theorem Ready.bit (h : Ready q x f (k+1)) :
    (Rule30.run x (date q k) (date q k) ^^ Rule30.run x (date q (k+1)) (date q (k+1)))=f (k+1) := by
  have t : Ready q x f k :=
    ⟨fun i l=>h.raw i (by omega),fun i l=>h.quiet i (by omega)⟩
  rw [h.report,t.report,parity]
  simp [Bool.xor_assoc]

end Rule30.Grid.Revisit.Majority.Trail.Sparse
