import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareWindow

/-! At one stationary site, a fixed three-tick readout distinguishes
waiting, left first, right first and simultaneous arrival. Its final
bit gives either equality or strict inequality, selected at the sender. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare

def sample (x : Row) (k : Nat) :=
  (Rule30.run x (8*k+2) 4,Rule30.run x (8*k+3) 4,Rule30.run x (8*k+4) 4)

def report (s u r : Bool) := (r,!u,if u then s ^^ r else !r)

private def face (s u r : Bool) : Row := fun i => atBit (view s u r) i.toNat

private theorem finite : ∀s u r : Bool,
    (Rule30.run (face s u r) 2 4,Rule30.run (face s u r) 3 4,
     Rule30.run (face s u r) 4 4)=report s u r := by decide +kernel

private theorem inside (x y : Row) (h : ∀i : Int,0≤i → i≤8 → x i=y i)
    (n : Nat) (i : Int) (l : ↑n≤i) (r : i+↑n≤8) :
    Rule30.run x n i=Rule30.run y n i := by
  induction n generalizing i with
  | zero => exact h _ l (by omega)
  | succ n ih =>
    rw [Rule30.run,Rule30.run,Rule30.step,Rule30.step,
      ih (i-1) (by omega) (by omega),ih i (by omega) (by omega),ih (i+1) (by omega) (by omega)]

private theorem seen (w v : Word) (n : Nat) (h : n<w.length) :
    atBit (w++v) n=atBit w n := by
  induction w generalizing n with
  | nil => simp at h
  | cons b w ih =>
    cases n with
    | zero => rfl
    | succ n => exact ih n (by simpa using h)

private theorem readout (x : Row) (k : Nat) (s u r : Bool) (z : Word)
    (h : channel (Rule30.run x (8*k)) 0 (view s u r++z)) :
    sample x k=report s u r := by
  have g (i : Int) (l : 0≤i) (y : i≤8) : Rule30.run x (8*k) i=face s u r i := by
    have p := h i.toNat
    rw [show (0:Int)+↑i.toNat=i by omega,seen _ _ _ (by change i.toNat<9;omega)] at p
    exact p
  rw [sample,run_add,run_add x (8*k) 3,run_add x (8*k) 4,
    inside _ _ g 2 4 (by decide) (by decide),inside _ _ g 3 4 (by decide) (by decide),
    inside _ _ g 4 4 (by decide) (by decide)]
  exact finite s u r

theorem measured (a b : Nat) (s d : Bool) (v : Word) (k : Nat)
    (h : k≤visit a b) :
    sample (input a b s d v) k=report s (k==6*a) (k==6*b) := by
  obtain ⟨z,g⟩ := previewAt a b s d v k h
  exact readout _ _ _ _ _ z g

theorem waiting (a b : Nat) (s d : Bool) (v : Word) (k : Nat)
    (h : k<visit a b) : sample (input a b s d v) k=(false,true,true) := by
  rw [measured _ _ _ _ _ _ (Nat.le_of_lt h)]
  unfold visit at h
  rw [show (k==6*a)=false by simp;omega,show (k==6*b)=false by simp;omega]
  rfl

def answer (a b : Nat) (s : Bool) := if s then decide (a<b) else decide (a=b)

theorem arrived (a b : Nat) (s d : Bool) (v : Word) :
    sample (input a b s d v) (visit a b)=(decide (b≤a),decide (b<a),answer a b s) := by
  rw [measured _ _ _ _ _ _ (Nat.le_refl _)]
  have w : (visit a b==6*a)=decide (a≤b) := by
    apply Bool.eq_iff_iff.mpr
    simp [visit] <;> omega
  have q : (visit a b==6*b)=decide (b≤a) := by
    apply Bool.eq_iff_iff.mpr
    simp [visit] <;> omega
  rw [w,q]
  rcases Nat.lt_trichotomy a b with l|l|l
  · rw [decide_eq_true (by omega : a≤b),decide_eq_false (by omega : ¬b≤a),
      decide_eq_false (by omega : ¬b<a),answer,decide_eq_true l,
      decide_eq_false (by omega : a≠b)]
    cases s <;> rfl
  · subst b
    cases s <;> simp [report,answer]
  rw [decide_eq_false (by omega : ¬a≤b),decide_eq_true (by omega : b≤a),
    decide_eq_true l,answer,decide_eq_false (by omega : ¬a<b),decide_eq_false (by omega : a≠b)]
  cases s <;> rfl

end Rule30.WriteChain.Strip.Head.Train.Compare
