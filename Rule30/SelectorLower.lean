import Rule30.SelectorProjection
import Rule30.Locality

/-!
A lower bound for a single raw output cell. Allow each initial
site to depend arbitrarily on at most one input, including
negated copies and constants. Every essential input whose effect
is not uniform must occur strictly inside the cone's western edge.
-/
namespace Rule30.Selector.Lower

variable {k t : Nat} {i : Int}

abbrev Val (k : Nat) := Input k → Bool

def answer (v : Val k) : Bool :=
  v (.data (fun j => v (.index j)))

theorem lookup_answer (f : Table k) (a : Address k) :
    answer (given f a) = f a := rfl

/-- Switch a single input from low to high. -/
def Change (q : Input k) (v w : Val k) : Prop :=
  v q=false ∧ w q=true ∧ ∀p,p≠q → v p=w p

/-- Every bit can both matter and be masked. -/
theorem sensitive (hk : 0<k) (q : Input k) :
    (∃v w, Change q v w ∧ answer v≠answer w) ∧
    (∃v w, Change q v w ∧ answer v=answer w) := by
  classical
  cases q with
  | data a =>
    let f : Table k := fun _ => false
    let g : Table k := fun b => decide (b=a)
    have h (z : Address k) : Change (.data a) (given f z) (given g z) := by
      refine ⟨rfl,by simp [given,g],?_⟩
      intro p ne
      cases p with
      | data b => simp [given,g,f,show b≠a by intro e;subst b;exact ne rfl]
      | index => rfl
    let b : Address k := fun j => !a j
    have ne : b≠a := by
      intro eq
      have w := congrFun eq ⟨0,hk⟩
      simp [b] at w
    exact ⟨⟨_,_,h a,by simp [lookup_answer,f,g]⟩,
      ⟨_,_,h b,by simp [lookup_answer,f,g,ne]⟩⟩
  | index j =>
    let a : Address k := fun _ => false
    let b : Address k := fun i => decide (i=j)
    have h (f : Table k) : Change (.index j) (given f a) (given f b) := by
      refine ⟨rfl,by simp [given,b],?_⟩
      intro p ne
      cases p with
      | data => rfl
      | index l => simp [given,b,a,show l≠j by intro e;subst l;exact ne rfl]
    exact ⟨⟨_,_,h (fun z => z j),by simp [lookup_answer,a,b]⟩,
      ⟨_,_,h (fun _ => false),rfl⟩⟩

theorem west {x y : Row} (h : ∀j,i-↑t<j → j≤i+↑t → x j=y j) :
    run x t i = run y t i ↔ x (i-↑t)=y (i-↑t) := by
  induction t generalizing i with
  | zero => simp [run]
  | succ t ih =>
    have a (j : Int) (lo : i≤j) (hi : j≤i+1) : run x t j=run y t j :=
      light_cone (fun l u v => h l (by omega) (by omega))
    simp only [run,step,localRule,a i (by omega) (by omega),a (i+1) (by omega) (by omega),
      Bool.xor_left_inj,ih (i:=i-1) (fun j u v => h j (by omega) (by omega)),
      show i-1-↑t=i-↑(t+1 : Nat) by omega]

/-- A fixed layout. Repetition, complementation and constants are allowed. -/
def Local (board : Val k → Row) (site : Int → Input k) : Prop :=
  ∀j v w,v (site j)=w (site j) → board v j=board w j

variable {board : Val k → Row} {site : Int → Input k}

theorem interior (h : Local board site) (q : Input k)
    (test : (∃v w, Change q v w ∧ answer v≠answer w) ∧
      (∃v w, Change q v w ∧ answer v=answer w))
    (ok : ∀v,run (board v) t i=answer v) :
    ∃j,i-↑t<j ∧ j≤i+↑t ∧ site j=q := by
  apply Classical.byContradiction
  intro no
  have eq (v w : Val k) (c : Change q v w) :
      answer v = answer w ↔ board v (i-↑t) = board w (i-↑t) := by
    rw [←ok,←ok]
    exact west fun j l u => h j v w (c.2.2 _ (fun e => no ⟨j,l,u,e⟩))
  obtain ⟨⟨v,w,c,d⟩,⟨a,b,f,g⟩⟩ := test
  apply d
  apply (eq v w c).mpr
  by_cases z : site (i-↑t)=q
  · rw [h _ v a (by rw [z,c.1,f.1]),h _ w b (by rw [z,c.2.1,f.2.1])]
    exact (eq a b f).mp g
  exact h _ v w (c.2.2 _ z)

end Rule30.Selector.Lower
