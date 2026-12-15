import Rule30.TwoUnary

/-!
A two-cell edit of the X operand leaves the Y instruction input
unchanged. A one-cell edit of the Y input leaves the X operand
unchanged. The actual OR/XOR dynamics deliver the selected values
to the detector, including on an originally nonterminal command.
-/
namespace Rule30.Two.Unary
open Double.Live
variable {x : Row} {b c : Train}

/-- X occupies a pair of equal bits at the beginning of the test. -/
def setX (x : Row) (r : Bool) : Row :=
  fun i => if i= -121 ∨ i= -122 then r else x i

/-- At the second instruction the same test site holds Y-positive. -/
def setY (x : Row) (s : Bool) : Row := fun i => if i= -121 then s else x i

def drive (x : Row) (r s : Bool) := setY (run (setX x r) 2) s

private theorem cone {x y : Row} (p : Int) (e : ∀ i≥p, x i=y i) (n : Nat) :
    ∀ i≥p+n, run x n i=run y n i := by
  induction n with
  | zero => simpa [run] using e
  | succ n ih =>
    intro i l
    rw [run,run,Rule30.step,Rule30.step,ih _ (by omega),ih _ (by omega),ih _ (by omega)]

private def one (p : Bool) : Train := fun n => if n=0 then true else p

/-- A comparison row with arbitrarily chosen next beads and the
same right side. Only the indicated finite suffix is used. -/
private def reference (x : Row) (r s : Bool) : Row := fun i =>
  if i≤0 then seed (one (!r)) (one s) 0 i else x i

private theorem fits (x : Row) (r s : Bool) :
    Fits (reference x r s) (one (!r)) (one s) := by
  intro i
  rw [reference,if_pos (by omega)]
  exact fits_seed _ _ _ i

private theorem same (h : Fits x b c) (u : b 0=true) (v : c 0=true)
    (r s : Bool) : ∀ i≥ -122, setX x r i=reference x r s i := by
  have a := (fits x r s).levels rfl rfl
  intro i l
  by_cases p : i= -121
  · subst i
    rw [setX,if_pos (Or.inl rfl),a.1];simp [one]
  by_cases q : i= -122
  · subst i
    rw [setX,if_pos (Or.inr rfl),a.2.2.1];simp [one]
  rw [setX,if_neg (by omega)]
  by_cases z : 0<i
  · rw [reference,if_neg (by omega)]
  obtain ⟨k,rfl⟩ : ∃ k : Nat, i= -↑k := ⟨(-i).toNat,by omega⟩
  rw [h k,fits x r s k]
  apply west_congr
  intro j jh
  by_cases low : j<64
  · simp only [Nat.zero_add,level,show j/64=0 by omega,u,v,one,if_true]
  rw [Nat.zero_add,level_high _ _ (by omega) (by omega),level_high _ _ (by omega) (by omega)]

theorem independent (h : Fits x b c) (u : b 0=true) (v : c 0=true)
    (r : Bool) : run (setX x r) 2 (-121)=c 1 := by
  have a := (fits x r (c 1)).levels rfl rfl
  have e : ∀ i≥ -123, setX x r i=reference x r (c 1) i := by
    intro i l
    by_cases k : i= -123
    · subst i
      rw [setX,if_neg (by decide),(h.levels u v).2.2.2,a.2.2.2];rfl
    exact same h u v r (c 1) i (by omega)
  exact (cone _ e 2 _ (by decide)).trans a.2.1

theorem actual (h : Fits x b c) (u : b 0=true) (v : c 0=true) :
    drive x (x (-121)) (run x 2 (-121))=run x 2 := by
  have a : setX x (x (-121))=x := by
    funext i
    rw [setX]
    split
    · rename_i k
      rcases k with rfl|rfl
      · rfl
      rw [(h.levels u v).1,(h.levels u v).2.2.1]
    rfl
  rw [drive,a]
  funext i
  rw [setY];split
  · subst i;rfl
  rfl

/-- Inject any pair of values at the two successive tests. The
first input controls whether either detector can fire. The second
selects which of the two fires. There is no earlier hit. -/
theorem forced (h : Fits x b c) (u : b 0=true) (v : c 0=true)
    (r s lt : Bool) (t : Nat) (ht : t≤57) :
    (detector lt).fires (run (drive x r s) t) ↔ t=57 ∧ r=true ∧ s=lt := by
  let y := reference x r s
  have g : ∀ i≥ -121, drive x r s i=run y 2 i := by
    intro i l
    rw [drive,setY]
    split
    · subst i
      exact ((fits x r s).taps rfl rfl).2.symm
    exact cone _ (same h u v r s) 2 i (by omega)
  have e : (detector lt).fires (run (drive x r s) t) ↔
      (detector lt).fires (run (run y 2) t) := by
    unfold Detector.fires
    apply forall_congr'
    intro i
    rw [cone _ g t _ (by change (-121:Int)+↑t≤ -64+↑i.val;omega)]
  rw [e,← run_add,(show Fits y (one (!r)) (one s) from fits x r s).event]
  constructor
  · rintro ⟨n,k,_,_,a,d⟩
    have p : n=0 := by omega
    subst n
    exact ⟨by omega,by simpa [one] using a,d⟩
  rintro ⟨rfl,rfl,rfl⟩
  exact ⟨0,rfl,rfl,rfl,rfl,rfl⟩

end Rule30.Two.Unary
