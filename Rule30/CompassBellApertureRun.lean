import Rule30.CompassBellApertureStep

/-!
The whole upper tape is part of the invariant. Its evolution is
defined independently by a one-sided Boolean map. Every pass that
does not fire restores the lower tape, including its clock phase.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Aperture

abbrev Tape := Nat → Bool

def board (T : Nat) (w : Tape) : Row := fun i =>
  if i<0 then wall T 0 (-1-i).toNat else w i.toNat

def prepare (T : Nat) (w : Tape) : Tape := fun i => board T w (↑i-↑T)

def update (w : Tape) : Tape := fun i => w i ^^ (w (i+1) || w (i+2))

def sweep : Nat → Tape → Tape
  | 0,w => w
  | t+1,w => update (sweep t w)

def advance (T : Nat) (w : Tape) : Tape := sweep T (prepare T w)

def word (T : Nat) (w : Tape) : Nat → Tape
  | 0 => w
  | n+1 => advance T (word T w n)

def Test (w : Tape) := w 0=false ∧ w 1=false

def Waiting (T : Nat) (w : Tape) (n : Nat) := ∀ k<n, ¬Test (word T w k)

def First (x : Row) (t : Nat) := Heard x t ∧ ∀ u<t, ¬Heard x u

variable {T n t : Nat} {w : Tape}

theorem aligned (T : Nat) (w : Tape) : Aligned T 0 (board T w) := by
  intro n
  rw [board,if_pos (by omega)]
  congr 1
  omega

theorem upper (T : Nat) (w : Tape) (i : Nat) : board T w i=w i := by rw [board,if_neg (by omega)];simp

theorem hit (T : Nat) (w : Tape) : Hit (board T w) ↔ Test w := by
  change board T w ↑(0:Nat)=false ∧ board T w ↑(1:Nat)=false ↔ _
  rw [upper,upper,Test]

theorem prepared (T : Nat) (w : Tape) (i : Nat) :
    prepare T w i=if i<T then wall T 0 (T-1-i) else w (i-T) := by
  rw [prepare,board]
  split <;> split <;> first | omega | congr 1;omega

theorem sweep_at (T : Nat) (w : Tape) (t i : Nat) :
    sweep t (prepare T w) i=run (board T w) t (↑i-↑T+↑t) := by
  induction t generalizing i with
  | zero => simp [sweep,prepare,run]
  | succ t ih =>
    rw [sweep,update,ih,ih,ih,run,step,localRule]
    rw [show (↑(i+1:Nat):Int)-↑T+↑t=↑i-↑T+↑(t+1:Nat) by omega,
        show (↑(i+2:Nat):Int)-↑T+↑t=↑i-↑T+↑(t+1:Nat)+1 by omega,
        show (↑i:Int)-↑T+↑(t+1:Nat)-1=↑i-↑T+↑t by omega]

theorem restart (p : 3≤T) (off : ¬Test w) :
    run (board T w) T=board T (advance T w) := by
  have h := (aligned T w).reset p (fun q => off ((hit T w).mp q))
  funext i
  rw [board]
  split
  · rename_i a
    have z := h (-1-i).toNat
    rw [show -1-(↑(-1-i).toNat:Int)=i by omega] at z
    exact z
  · rw [advance,sweep_at]
    congr 1
    omega

theorem later (x : Row) (t u : Nat) : Heard x (t+u) ↔ Heard (run x t) u := by
  simp only [Heard,Nat.add_assoc,run_add]

theorem Waiting.passes (a : Waiting T w n) (p : 3≤T) :
    run (board T w) (T*n)=board T (word T w n) ∧
    ∀ t<T*n, ¬Heard (board T w) t := by
  induction n with
  | zero => simp [run,word]
  | succ n ih =>
    obtain ⟨r,q⟩ := ih (fun k h => a k (by omega))
    have u := a n (by omega)
    rw [Nat.mul_succ,run_add,r,restart p u,word]
    refine ⟨rfl,?_⟩
    intro t h
    by_cases b : t<T*n
    · exact q t b
    rw [show t=T*n+(t-T*n) by omega,later,r]
    exact (aligned _ _).quiet p (fun v => u ((hit ..).mp v)) _ (by omega)

theorem Waiting.detect (a : Waiting T w n) (p : 3≤T) :
    Heard (board T w) (T*n+1) ↔ Test (word T w n) := by
  rw [later,(a.passes p).1,(aligned _ _).heard p,hit]

theorem Waiting.first (a : Waiting T w n) (p : 3≤T) (g : Test (word T w n)) :
    First (board T w) (T*n+1) := by
  obtain ⟨r,q⟩ := a.passes p
  refine ⟨(a.detect p).mpr g,?_⟩
  intro t h
  by_cases b : t<T*n
  · exact q t b
  rw [show t=T*n+0 by omega,later,r]
  exact (aligned _ _).early

/-- The detector is armed on every tick. Its definition contains no
period, clock phase, word length or upper bound on elapsed time. -/
theorem correct (T : Nat) (w : Tape) (p : 3≤T) :
    (∃ t, Heard (board T w) t) ↔ ∃ n, Test (word T w n) := by
  constructor
  · rintro ⟨t,h⟩
    by_cases g : ∃ n, Test (word T w n)
    · exact g
    have a : Waiting T w (t+1) := fun k _ u => g ⟨k,u⟩
    have b := Nat.mul_le_mul_right (t+1) (show 1≤T by omega)
    exact False.elim ((a.passes p).2 t (by omega) h)
  rintro ⟨n,h⟩
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases a : ∃ k<n, Test (word T w k)
    · obtain ⟨k,e,v⟩ := a
      exact ih k e v
    have b : Waiting T w n := fun k e v => a ⟨k,e,v⟩
    exact ⟨_,(b.detect p).mpr h⟩

end Rule30.Rotor.Front.Pair.Compass.Bell.Aperture
