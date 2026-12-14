import Rule30.ForwardQuarterChain

/-!
One independent input per level. It can be a source value, a
physical local control or the requested hold/toggle decision.
A finite time shift of a finite nonzero row supplies all requested
values. The same construction also describes the enumeration
on a single unmodified orbit.
-/
namespace Rule30.ForwardQuarter
open RingScan
open ForwardWall (Edge)

inductive Kind
  | source
  | control
  | action
  deriving DecidableEq, Repr

def localBit (s : Nat → Nat) (x : Tape) (i : Nat) :=
  signal x (s (i+1)) (plan s x i)

def inspect (s : Nat → Nat) (x : Tape) (g : Nat → Kind) (i : Nat) :=
  match g i with
  | .source => digit s x i
  | .control => localBit s x i
  | .action => command s x i

def rowAt (x : Tape) (k : Nat) := visit x (period 0) k

def encode (s : Nat → Nat) (x : Tape) (g : Nat → Kind) (v : Tape) : Nat → Nat
  | 0 => 0
  | i+1 =>
    let m := encode s x g v i
    if inspect s (rowAt x m) g i=v i then m else m+2^i

def program (s : Nat → Nat) (x : Tape) (g : Nat → Kind) (v : Tape) (n : Nat) :=
  rowAt x (encode s x g v n)

def Agree (x y : Tape) (n : Nat) := ∀ i<n, x i=y i

variable {x : Tape} {s : Nat → Nat} {i j n f : Nat}

theorem Scale.local_step (h : Scale s x) (i : Nat) :
    localBit s (steps x (period i)) i=(!localBit s x i) := by
  rw [localBit,h.plan_same (Nat.le_refl _)]
  exact (h.stage i).invert

theorem Scale.earlier_local (h : Scale s x) (e : i<j) :
    localBit s (steps x (period j)) i=localBit s x i := by
  rw [localBit,localBit,h.plan_same (Nat.le_of_lt e)]
  have l : s (i+1)≤s j := by
    by_cases z : i+1=j
    · rw [z];exact Nat.le_refl _
    exact Nat.le_of_lt (h.order (by omega))
  have m := (h (i+1)).room
  unfold signal pulse drive
  rw [(h j).low _ (by omega),(h j).low _ (by omega)]

theorem Scale.inspect_step (h : Scale s x) (g : Nat → Kind) (i : Nat) :
    inspect s (steps x (period i)) g i=(!inspect s x g i) := by
  unfold inspect
  split
  · exact h.digit_step i
  · exact h.local_step i
  exact h.command_step i

theorem Scale.earlier (h : Scale s x) (g : Nat → Kind) (e : i<j) :
    inspect s (steps x (period j)) g i=inspect s x g i := by
  unfold inspect
  split
  · exact h.earlier_digit e
  · exact h.earlier_local e
  exact h.earlier_command e

theorem amount (s : Nat → Nat) (x : Tape) (g : Nat → Kind) (v : Tape) (n : Nat) :
    encode s x g v n<2^n := by
  induction n with
  | zero => simp [encode]
  | succ n ih =>
    rw [encode,Nat.pow_succ]
    split <;> omega

theorem phase_add (x : Tape) (m n : Nat) : rowAt x (m+n)=rowAt (rowAt x m) n := by
  unfold rowAt visit
  rw [Nat.mul_add,steps_add]

theorem unit (x : Tape) (i : Nat) : rowAt x (2^i)=steps x (period i) := by
  unfold rowAt visit
  rw [show period 0*2^i=period i by simpa using (multiple (Nat.zero_le i)).symm]

theorem realized (h : Scale s x) (g : Nat → Kind) (v : Tape) (n : Nat) :
    Agree (inspect s (program s x g v n) g) v n := by
  induction n with
  | zero => intro i e;omega
  | succ n ih =>
    have a : Scale s (program s x g v n) := h.shift _
    intro i l
    unfold program
    rw [encode]
    split
    next w =>
      by_cases z : i=n
      · rw [z];exact w
      exact ih i (by omega)
    next w =>
      rw [phase_add,unit]
      change inspect s (steps (program s x g v n) (period n)) g i=v i
      by_cases z : i=n
      · rw [z,a.inspect_step]
        exact (show ∀ a b : Bool, a≠b → (!a)=b by decide) _ _ w
      rw [a.earlier _ (by omega)]
      exact ih _ (by omega)

theorem finite (e : Edge x f) (s : Nat → Nat) (g : Nat → Kind) (v : Tape) (n : Nat) :
    Edge (program s x g v n) (f+2*(period 0*encode s x g v n)) := e.march _

theorem Scale.parity (h : Scale s x) (g : Nat → Kind) (i k : Nat) :
    inspect s (visit x (period i) k) g i=
      (inspect s x g i ^^ decide (k%2=1)) := by
  induction k with
  | zero => rw [visit,Nat.mul_zero,steps];simp
  | succ k ih =>
    have a : Scale s (visit x (period i) k) := h.shift _
    rw [visit_next,a.inspect_step,ih]
    by_cases e : k%2=1
    · simp [e,show ¬(k+1)%2=1 by omega]
    simp [e,show (k+1)%2=1 by omega]

theorem Scale.same (h : Scale s x) (g : Nat → Kind) (n m : Nat) :
    Agree (inspect s (rowAt x m) g) (inspect s x g) n ↔ 2^n ∣ m := by
  induction n with
  | zero => simp [Agree]
  | succ n ih =>
    have q (l : Nat) : inspect s (rowAt x (2^n*l)) g n=inspect s x g n ↔ l%2=0 := by
      have f : rowAt x (2^n*l)=visit x (period n) l := by
        unfold rowAt visit
        rw [←Nat.mul_assoc,show period 0*2^n=period n by
          simpa using (multiple (Nat.zero_le n)).symm]
      rw [f,h.parity]
      by_cases e : l%2=1
      · simp [e]
      simp [show l%2=0 by omega]
    rw [Nat.pow_succ]
    constructor
    · intro a
      obtain ⟨l,v⟩ := ih.mp (fun i e => a i (by omega))
      have w := a n (by omega)
      rw [v] at w ⊢
      obtain ⟨j,r⟩ := Nat.dvd_of_mod_eq_zero ((q l).mp w)
      exact ⟨j,by rw [r,Nat.mul_assoc]⟩
    rintro ⟨l,v⟩ i e
    rw [Nat.mul_assoc] at v
    by_cases z : i=n
    · rw [z,v]
      exact (q _).mpr (by omega)
    exact ih.mpr ⟨2*l,v⟩ i (by omega)

theorem Scale.all (h : Scale s x) (g : Nat → Kind) (v : Tape) (n k : Nat) :
    ∃ m<2^n, Agree (inspect s (rowAt x (k+m)) g) v n := by
  have a : Scale s (rowAt x k) := h.shift _
  refine ⟨encode s (rowAt x k) g v n,amount _ _ _ _ _,?_⟩
  rw [phase_add]
  exact realized a g v n

theorem Scale.unique (h : Scale s x) (g : Nat → Kind) (n k : Nat)
    (a : i<2^n) (b : j<2^n)
    (e : Agree (inspect s (rowAt x (k+i)) g) (inspect s (rowAt x (k+j)) g) n) :
    i=j := by
  have f (r t : Nat) (l : r<t) (w : t<2^n)
      (u : Agree (inspect s (rowAt x (k+t)) g) (inspect s (rowAt x (k+r)) g) n) : False := by
    have c : Scale s (rowAt x (k+r)) := h.shift _
    have d : 2^n ∣ t-r := (c.same g n _).mp (by
      rw [←phase_add,show k+r+(t-r)=k+t by omega]
      exact u)
    have := Nat.le_of_dvd (by omega) d
    omega
  by_cases l : i<j
  · exact False.elim (f i j l b (fun z l => (e z l).symm))
  by_cases w : j<i
  · exact False.elim (f j i w a e)
  omega

end Rule30.ForwardQuarter
