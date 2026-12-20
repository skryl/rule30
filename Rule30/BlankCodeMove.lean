import Rule30.BlankCodeRule

/-!
Translate each macro update into the frame of its west-moving edge.
If the eastern bit always passes through, a finite prefix returns
after enough doublings. When there is no response to a lone central
one, restrict to the even sites to recover the same property.
-/
namespace Rule30.BlankCode

variable {m n t : Nat} {w x y : Row} {b d : Int}

variable {g : Gate} {a : Bool}

def move (g : Gate) (x : Row) : Row := fun i => update g x (i-1)

def orbit (g : Gate) (x : Row) : Nat → Row
  | 0 => x
  | k+1 => move g (orbit g x k)

theorem move_at (g : Gate) (x : Row) (i : Int) :
    move g x i = (x (i-2) ^^ g (x (i-1)) (x i)) := by
  rw [move,update,Int.sub_add_cancel,show i-1-1=i-2 by omega]

theorem orbit_add (g : Gate) (x : Row) (u v : Nat) :
    orbit g x (u+v)=orbit g (orbit g x u) v := by
  induction v with
  | zero => rfl
  | succ v ih => rw [←Nat.add_assoc,orbit,ih,orbit]

theorem moving (e : Last m w d) (c : Closed m w) (x : Row) (t : Nat) :
    ∀ j : Int, run (code m w x) (m*t) (j-↑(m*t)) = code m w (orbit (gate m w d) x t) j := by
  have a := e.lo
  have b := e.hi
  induction t with
  | zero => simp [run,orbit]
  | succ t ih =>
    intro j
    let y := orbit (gate m w d) x t
    have h : run (code m w x) (m*t) = code m w (fun i => y (i+↑t)) := by
      funext i
      have z := ih (i+↑(m*t:Nat))
      rw [Int.add_sub_cancel,Int.natCast_mul, Int.mul_comm (m:Int) ↑t,
        shifted w y (by omega)] at z
      exact z
    rw [Nat.mul_succ,run_add,h,e.output c,Int.natCast_add,Int.natCast_mul,
      show j-(↑m*↑t+(m:Int))=j+(-↑t-1)*↑m by rw [Int.mul_comm (m:Int) ↑t,
        Int.sub_mul,Int.neg_mul,Int.one_mul];omega,shifted _ _ (by omega),orbit]
    have f : (fun i => update (gate m w d) (fun l => y (l+↑t)) (i+(-↑t-1))) =
        move (gate m w d) y := by
      funext i
      simp only [update,move,show i+(-↑t-1)-1+↑t=i-1-1 by omega,
        show i+(-↑t-1)+↑t=i-1 by omega,show i+(-↑t-1)+1+↑t=i-1+1 by omega]
    rw [f]

def Good (g : Gate) (a : Bool) :=
  g false false=false ∧ g false true=true ∧
  g true false=a ∧ (a=true → g true true=false)

def Sparse (a : Bool) (x : Row) :=
  (∀ i, i<0 → x i=false) ∧ (a=false → ∀ i : Int, i%2=1 → x i=false)

theorem Sparse.step (u : Good g a) (s : Sparse a x) : Sparse a (move g x) := by
  constructor
  · intro i hi
    rw [move_at,s.1 _ (by omega),s.1 _ (by omega),s.1 _ hi,u.1];rfl
  · intro off i odd
    rw [move_at,s.2 off _ (by omega),s.2 off _ odd]
    cases x (i-1)
    · rw [u.1];rfl
    · rw [u.2.2.1,off];rfl

theorem Sparse.after (u : Good g a) (s : Sparse a x) (t : Nat) : Sparse a (orbit g x t) := by
  induction t with
  | zero => exact s
  | succ t ih => exact ih.step u

theorem Sparse.pass (u : Good g a) (s : Sparse a x) (r : Sparse a y) (j : Int)
    (h : ∀ i, i<j → x i=y i) :
    (move g x j ^^ move g y j) = (x j ^^ y j) := by
  rw [move_at,move_at,h _ (by omega),h _ (by omega)]
  have law : ∀ c : Bool,
      (y (j-1)=true → a=false → c=false) →
      g (y (j-1)) c = ((y (j-1) && a) ^^ c) := by
    intro c e
    cases p : y (j-1) <;> cases c
    · rw [u.1];rfl
    · rw [u.2.1];rfl
    · rw [u.2.2.1];simp
    · cases z : a
      · cases e p z
      · rw [u.2.2.2 z];rfl
  have odd (e : y (j-1)=true) (off : a=false) : j%2=1 := by
    have q : (j-1)%2≠1 := fun p => by rw [r.2 off _ p] at e;contradiction
    omega
  rw [law _ (fun e f => s.2 f j (odd e f)),
    law (y j) (fun e f => r.2 f j (odd e f))]
  simp only [←Bool.xor_assoc]
  generalize y (j-2)=l;generalize (y (j-1) && a)=z
  cases l <;> cases z <;> cases x j <;> cases y j <;> rfl

end Rule30.BlankCode
