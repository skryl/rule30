import Rule30.ComplexityStrideTwin

/-!
A prescribed stream of shielded triples at a moving boundary. Each
two-tick command needs three cells in a finite starting patch. Its
contents can depend on earlier commands. The construction gives no
projection guarantee for the encoder.
-/
namespace Rule30.Complexity.Stride.Script
set_option Elab.async false

structure Letter where
  b : Bool
  c : Bool
  d : Bool
  safe : (b || (c ^^ d))=true

abbrev Stream := Nat → Letter

/-- Recover columns farther west by solving the two-tick local rule.
The second argument is the offset and the third counts turns. -/
def lane (s : Stream) (i j : Nat) : Bool :=
  match i with
  | 0 => (s j).b
  | 1 => (s j).c
  | 2 => (s j).d
  | k+3 => lane s k (j+1) ^^
      ((lane s k j || lane s (k-1) j) && (lane s (k+1) j == lane s (k+2) j))
termination_by i
decreasing_by all_goals omega

def sheet (s : Stream) (j : Nat) : Frame := fun i => lane s i j

theorem front (s : Stream) (j : Nat) :
    sheet s j 0=(s j).b ∧ sheet s j 1=(s j).c ∧ sheet s j 2=(s j).d := by
  simp [sheet,lane]

theorem safe (s : Stream) (j : Nat) : guarded (sheet s j)=true := by
  obtain ⟨a,b,c⟩ := front s j
  rw [openEnd,a,b,c]
  exact (s j).safe

theorem rows (s : Stream) (j : Nat) : advance (sheet s j)=sheet s (j+1) := by
  funext i
  rw [advance,formula]
  have e : sheet s j (i+3)=(sheet s (j+1) i ^^
      ((sheet s j i || sheet s j (i-1)) && (sheet s j (i+1) == sheet s j (i+2)))) := by
    unfold sheet
    rw [lane]
  rw [e,Bool.xor_assoc,Bool.xor_self,Bool.xor_false]

variable {x : Row} {s : Stream} {u : Int} {m n j : Nat}

theorem full (h : Holds x u (sheet s 0)) (j : Nat) :
    Holds (run x (2*j)) (u-j) (sheet s j) := by
  induction j with
  | zero => simpa [run]
  | succ j ih =>
    rw [Nat.mul_succ,run_add,show u-↑(j+1:Nat)=u-j-1 by omega,←rows]
    exact evolve ih (safe s j)

def First (x : Row) (u : Int) (v : Frame) (n : Nat) : Prop :=
  ∀i<n, x (u-↑(i:Nat))=v i

theorem turn (h : First x u (sheet s j) (m+3)) :
    First (run x 2) (u-1) (sheet s (j+1)) m := by
  intro i l
  rw [←rows,advance,pair,h i (by omega),h (i+1) (by omega),
    h (i+2) (by omega),h (i+3) (by omega)]
  cases i with
  | zero => exact shield _ _ _ _ _ (safe s j)
  | succ i =>
    rw [show u-↑(i+1:Nat)+1=u-i by omega,h i (by omega)]
    rfl

theorem finite (h : First x u (sheet s 0) n) (j : Nat) (l : 3*j≤n) :
    First (run x (2*j)) (u-j) (sheet s j) (n-3*j) := by
  induction j with
  | zero => simpa [run]
  | succ j ih =>
    rw [Nat.mul_succ,run_add,show u-↑(j+1:Nat)=u-j-1 by omega]
    apply turn
    rw [show n-3*(j+1)+3=n-3*j by omega]
    exact ih (by omega)

theorem bounded (s z : Stream) (i j : Nat)
    (h : ∀k, j≤k → 3*k≤3*j+i → s k=z k) :
    lane s i j=lane z i j := by
  induction i using Nat.strongRecOn generalizing j with
  | ind i ih =>
    match i with
    | 0 | 1 | 2 => rw [lane,lane,h j (by omega) (by omega)]
    | i+3 =>
      conv => lhs; rw [lane]
      conv => rhs; rw [lane]
      rw [ih i (by omega) (j+1) (fun k x y => h k (by omega) (by omega)),
        ih i (by omega) j (fun k x y => h k x (by omega)),
        ih (i-1) (by omega) j (fun k x y => h k x (by omega)),
        ih (i+1) (by omega) j (fun k x y => h k x (by omega)),
        ih (i+2) (by omega) j (fun k x y => h k x (by omega))]

theorem labels (h : First x u (sheet s 0) (3*n)) (l : j<n) :
    run x (2*j) (u-j)=(s j).b ∧
    run x (2*j) (u-j-1)=(s j).c ∧
    run x (2*j) (u-j-2)=(s j).d := by
  obtain ⟨a,b,c⟩ := front s j
  have q := finite h j (by omega)
  exact ⟨by simpa using (q 0 (by omega)).trans a,
    (q 1 (by omega)).trans b,(q 2 (by omega)).trans c⟩

end Rule30.Complexity.Stride.Script
