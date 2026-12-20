import Rule30.GridRevisitPhaseForkScript

/-!
A compiler for testing a supplied assignment against a list of clauses.
Each literal emits a fixed pair of jobs with one operand supplied by
that variable or its complement. Every such pair costs one charge. The
reset after a clause costs another charge exactly when that clause is
false. The first reset also checks the fetched payload as an enable bit.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Fork.Fetch.Cnf
open HiddenFollow.Pair (Bits)

structure Literal where
  index : Nat
  negative : Bool
  deriving DecidableEq

abbrev Formula := List (List Literal)

def Literal.read (a : Literal) (x : Bits) := x a.index ^^ a.negative
def holds (v : List Literal) (x : Bits) := v.any (fun a => a.read x)
def valid (φ : Formula) (x : Bits) := φ.all (fun v => holds v x)
def violations (φ : Formula) (x : Bits) :=
  (φ.filter (fun v => !holds v x)).length
def bias (φ : Formula) := φ.flatten.length
def extent (φ : Formula) := 1+2*bias φ+φ.length

def reset : Job := ⟨[],.load false⟩
def invert : Job := ⟨[],.load true⟩
def test (a : Literal) (x : Bits) : Job := ⟨[],.nand (!(a.read x))⟩

def clause (v : List Literal) (x : Bits) : List Job :=
  v.flatMap (fun a => [invert,test a x]) ++ [reset]
def compile (φ : Formula) (x : Bits) : List Job :=
  reset :: φ.flatMap (fun v => clause v x)

theorem correct (φ : Formula) (x : Bits) : violations φ x=0 ↔ valid φ x=true := by
  induction φ with
  | nil => simp [violations,valid]
  | cons v φ ih =>
    cases h : holds v x <;> simp [violations,valid,List.filter_cons,h] at ih ⊢

theorem pair (a : Literal) (x : Bits) (d : Bool) :
    (test a x).eval (invert.eval d)=(d || a.read x) ∧
    (!d).toNat+(!(invert.eval d)).toNat=1 := by
  cases d <;> simp [test,invert,Job.eval,Op.eval]

theorem clause_size (v : List Literal) (x : Bits) (u : List Job) :
    (clause v x ++ u).length=2*v.length+1+u.length ∧
    records (clause v x ++ u)=2*v.length+1+records u := by
  induction v with
  | nil =>
    rw [show clause [] x=[reset] by rfl,List.singleton_append,records,
      show reset.count=1 by rfl]
    simp;omega
  | cons a v ih =>
    rw [show clause (a::v) x=invert::test a x::clause v x by rfl,
      List.cons_append,List.cons_append,List.length_cons,List.length_cons,List.length_cons,
      records,records,show invert.count=1 by rfl,show (test a x).count=1 by rfl]
    omega

theorem clause_run (v : List Literal) (x : Bits) (u : List Job) (d : Bool) :
    value d (clause v x ++ u)=value false u ∧
    charge d (clause v x ++ u)=v.length+(!(d || holds v x)).toNat+charge false u := by
  induction v generalizing d with
  | nil =>
    rw [show clause [] x=[reset] by rfl,List.singleton_append,value,charge,
      show reset.eval d=false by cases d <;> rfl]
    simp [holds]
  | cons a v ih =>
    obtain ⟨r,t⟩ := pair a x d
    obtain ⟨g,k⟩ := ih (d || a.read x)
    rw [show clause (a::v) x=invert::test a x::clause v x by rfl,List.cons_append,List.cons_append,
      value,value,charge,charge,r,g,k,List.length_cons,
      show (d || holds (a::v) x)=((d || a.read x) || holds v x) by simp [holds,Bool.or_assoc]]
    exact ⟨rfl,by omega⟩

theorem collection (φ : Formula) (x : Bits) :
    let u := φ.flatMap (fun v => clause v x)
    u.length=2*bias φ+φ.length ∧ records u=2*bias φ+φ.length ∧
    value false u=false ∧ charge false u=bias φ+violations φ x := by
  induction φ with
  | nil => simp [bias,records,value,charge,violations]
  | cons v φ ih =>
    dsimp only at ih ⊢
    let u := φ.flatMap (fun w => clause w x)
    obtain ⟨l,r⟩ := clause_size v x u
    obtain ⟨g,k⟩ := clause_run v x u false
    rw [List.flatMap_cons,l,r,g,k,Bool.false_or,List.length_cons,
      show bias (v::φ)=v.length+bias φ by simp [bias]]
    unfold u
    rw [ih.1,ih.2.1,ih.2.2.1,ih.2.2.2]
    cases h : holds v x <;> simp only [violations,List.filter_cons,h] at ih ⊢ <;>
      simp only [Bool.not_true,Bool.not_false,Bool.toNat_true,Bool.toNat_false,
        if_true,if_false,Bool.false_eq_true,List.length_cons] <;> simp only [true_and] <;> omega

theorem compiled (φ : Formula) (x : Bits) (d : Bool) :
    (compile φ x).length=extent φ ∧ records (compile φ x)=extent φ ∧
    value d (compile φ x)=false ∧
    charge d (compile φ x)=bias φ+(!d).toNat+violations φ x := by
  obtain ⟨l,r,g,k⟩ := collection φ x
  rw [compile,List.length_cons,records,value,charge,show reset.count=1 by rfl,
    show reset.eval d=false by cases d <;> rfl,l,r,g,k,extent]
  exact ⟨by omega,by omega,rfl,by omega⟩

end Rule30.Grid.Revisit.PhaseCounter.Fork.Fetch.Cnf
