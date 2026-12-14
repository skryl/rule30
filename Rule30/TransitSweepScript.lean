import Rule30.TransitSweepProgram

/-!
The two independent inputs of a gate program any unary Boolean
instruction on its live control. An instruction has a unique code
for that stage. The code depends on the stage calibration and the
truth table alone. The compiled launch can of course depend also
on the initial control and the rest of the tape.
-/
namespace Rule30.Transit.Sweep
open Arithmetic (Tape Agree)
open Link (push)
open Carrier (ray)
open Wake (tap)

abbrev Command := Bool → Bool

def Gate.encode (g : Gate) (f : Command) : Input :=
  (f false ^^ f true ^^ g.right,f g.left ^^ g.z)

def script (d : Device) : Nat → List Command → List Input
  | _, [] => []
  | n, f::fs => (gate d n).encode f :: script d (n+1) fs

def execute (a : Bool) (fs : List Command) := fs.foldl (fun x f => f x) a

theorem Gate.correct (g : Gate) (f : Command) (a : Bool) :
    g.apply a (g.encode f).1 (g.encode f).2=f a := by
  have e : ∀ z l r x y a : Bool,
      (((if l then y else x) ^^ z) ^^
        (z ^^ ((a ^^ l) && (x ^^ y ^^ r ^^ r))))=(if a then y else x) := by decide
  have h := e g.z g.left g.right (f false) (f true) a
  have v (b : Bool) : (if b then f true else f false)=f b := by cases b <;> rfl
  rw [v,v] at h
  exact h

theorem Gate.unique (g : Gate) (f : Command) (v : Input)
    (h : ∀ a, g.apply a v.1 v.2=f a) : g.encode f=v := by
  rw [Gate.encode,← h,← h,← h]
  obtain ⟨z,l,r⟩ := g
  obtain ⟨b,c⟩ := v
  exact (show ∀ z l r b c : Bool,
    let g : Gate := ⟨z,l,r⟩
    (g.apply false b c ^^ g.apply true b c ^^ r,g.apply l b c ^^ z)=(b,c)
    by decide) z l r b c

variable (d : Device) (n : Nat) (a : Bool) (fs : List Command)

theorem script.length : (script d n fs).length=fs.length := by
  induction fs generalizing n with
  | nil => rfl
  | cons _ _ ih => rw [script,List.length_cons,List.length_cons,ih]

theorem script.code (j : Nat) (lt : j<fs.length) :
    (script d n fs)[j]'(by rw [script.length];omega)=(gate d (n+j)).encode fs[j] := by
  induction fs generalizing n j with
  | nil => simp at lt
  | cons f fs ih =>
    cases j with
    | zero => rfl
    | succ j =>
      simpa only [script,List.getElem_cons_succ,show n+(j+1)=n+1+j by omega] using
        ih (n+1) j (by simp at lt;omega)

theorem script.result : reduce d n a (script d n fs)=execute a fs := by
  induction fs generalizing n a with
  | nil => rfl
  | cons f fs ih =>
    rw [script,reduce,Gate.correct,ih]
    rfl

theorem run_script (m : Nat) (v : Tape) (lo : Nat) :
    let q := choose d n a (script d n fs) m v lo
    lo≤q ∧ state d n q 0 0=a ∧
      (∀ j, (l : j<fs.length) →
        operand d n q j=(gate d (n+j)).encode fs[j] ∧
        state d n q (j+1) 0=fs[j] (state d n q j 0)) ∧
      Agree (m+1) (state d n q fs.length) (push (execute a fs) v) := by
  let q := choose d n a (script d n fs) m v lo
  obtain ⟨h,u,p,t⟩ := program d n a (script d n fs) m v lo
  rw [script.length,script.result] at t
  refine ⟨h,u,fun j lt => ?_,t⟩
  have e := (p j (by rw [script.length];omega)).trans (script.code d n fs j lt)
  refine ⟨e,?_⟩
  rw [scan,← show (operand d n q j).1 = state d n q j 1 by rfl,
    ← show (operand d n q j).2 = state d n q j 2 by rfl,e,Gate.correct]

/-- The final independent word is physically present at its
calibrated addresses. The minimum launch accounts for settling. -/
theorem loaded (m : Nat) (v : Tape) (lo : Nat) :
    let i := fs.length
    let q := choose d n a (script d n fs) m v (lo+d.settle (level (n+i)+(m+1)))
    lo≤q ∧ ∀ j, j<m →
      ray d.row (tick d n q i+delay d (n+i) (j+1))
        (tap d.row d.a (level (n+i)+(j+1)))=v j := by
  let i := fs.length
  let b := lo+d.settle (level (n+i)+(m+1))
  let q := choose d n a (script d n fs) m v b
  obtain ⟨s,_,_,h⟩ := run_script d n a fs m v b
  have low : d.settle (level (n+i)+(m+1))≤q :=
    Nat.le_trans (Nat.le_add_left ..) s
  refine ⟨Nat.le_trans (Nat.le_add_right ..) s,fun j l => ?_⟩
  have e := finite d n q i i (m+1) low (Nat.le_refl _) (j+1) (by omega)
  exact e.symm.trans (h _ (by omega))

end Rule30.Transit.Sweep
