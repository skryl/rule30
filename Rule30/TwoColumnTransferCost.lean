import Rule30.TwoColumnTransferRate

/-! Pay for an increase with one or two tests of the opposite axis.
While X stays positive only the X increment at low Y can raise
the weighted total after a group of instructions. -/
namespace Rule30.Two.Column.Path.Transfer
open Reach
open Ray (Table Label State)
open Route (swapped exchange)
variable {m : Nat} {p : Table m} {s : State m} {h b i t : Nat} {q r : Label m}
variable {k j n d T : Nat}

def cost (k : Nat) (s : State m) := k*s.x+s.y

def low (q : Label m) (k : Nat) (s : State m) := s.pc=q ∧ s.y<k

def block (p : Table m) (q : Label m) (s : State m) (k d : Nat) :=
  0<d ∧ (∀ i, i<d → cost k (stateAt p s i)≤cost k s+2) ∧
    (cost k (stateAt p s d)≤cost k s ∨
      low q k s ∧ cost k (stateAt p s d)≤cost k s+2)

theorem one (g : cost k (step p s)≤cost k s) : block p q s k 1 :=
  ⟨by decide,fun i l => by
    rw [show i=0 by omega];change cost k s≤cost k s+2;omega,Or.inl g⟩

theorem payX (a : Rate p q k) (g : p s.pc=.incX r) (l : p r≠.halt) :
    ∃ d, block p q s k d := by
  have e := a.1 _ _ g l
  obtain ⟨j,n,z,f,u,v⟩ := a.2
  rw [e,f] at g
  cases Instr.incX.inj g
  by_cases b : s.y<k
  · refine ⟨1,by decide,?_,Or.inr ⟨⟨e,b⟩,?_⟩⟩
    · intro i t;rw [show i=0 by omega];change cost k s≤cost k s+2;omega
    change cost k (step p s)≤cost k s+2
    rcases a.values with rfl|rfl <;> simp [cost,step,e,f] <;> omega
  rcases v with ⟨rfl,_⟩|⟨rfl,i,j,w⟩
  · refine ⟨2,by decide,?_,Or.inl ?_⟩
    · intro i t
      rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;>
        simp [cost,stateAt,iterateSource,step,e,f] <;> omega
    change cost 1 (step p (step p s))≤cost 1 s
    simp [cost,step,e,f,u,show s.y≠0 by omega]
    omega
  refine ⟨3,by decide,?_,Or.inl ?_⟩
  · intro x b'
    rcases (show x=0 ∨ x=1 ∨ x=2 by omega) with rfl|rfl|rfl <;>
      simp [cost,stateAt,iterateSource,step,e,f,u,show s.y≠0 by omega] <;> omega
  change cost 2 (step p (step p (step p s)))≤cost 2 s
  simp [cost,step,e,f,u,w,show s.y≠0 by omega,show s.y-1≠0 by omega]
  omega

theorem payY (a : Rate p q k) {v : Label m} (c : Rate (swapped p) v j)
    (g : p s.pc=.incY r) (l : p r≠.halt) (x : 0<s.x) : block p q s k 2 := by
  have t : swapped p s.pc=.incX r := by simp [swapped,g]
  have h : swapped p r≠.halt := by cases f : p r <;> simp [swapped,f] <;> contradiction
  have e := c.1 _ _ t h
  obtain ⟨i,n,z,f,u,_⟩ := c.2
  rw [e,f] at t
  cases Instr.incX.inj t
  have b : p r=.decX n z := by
    cases w : p r <;> simp [swapped,w] at u <;> simp [u]
  refine ⟨by decide,?_,Or.inl ?_⟩
  · intro d b'
    rcases (show d=0 ∨ d=1 by omega) with rfl|rfl <;>
      simp [cost,stateAt,iterateSource,step,g] <;> omega
  change cost k (step p (step p s))≤cost k s
  rcases a.values with rfl|rfl <;> simp [cost,step,g,b,Nat.ne_of_gt x] <;> omega

theorem payment (a : Rate p q k) (c : Rate (swapped p) r j) (x : 0<s.x)
    (l : p (step p s).pc≠.halt) : ∃ d, block p q s k d := by
  cases g : p s.pc with
  | incX _ => exact payX a g (by simpa [step,g] using l)
  | incY _ => exact ⟨2,payY a c g (by simpa [step,g] using l) x⟩
  | _ =>
    refine ⟨1,one ?_⟩
    rcases a.values with rfl|rfl <;> by_cases w : s.y=0 <;>
      simp [cost,step,g,Nat.ne_of_gt x,w] <;> omega

end Rule30.Two.Column.Path.Transfer
