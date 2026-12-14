import Rule30.ForwardBranch

/-!
Two ordinary orbits first differ on a finite initial interval. At one
sample their observed windows differ just at a newly computed XOR.
On the original orbit all subsequent allocated pairs are nonzero.
On the other they are all zero. Separately, a single physical edit at
that sample suffices to change the next allocation.
-/
namespace Rule30.Twin.Dual.Bank
open RingScan

variable (D : Nat) (v : Nat → Pair) (f : Nat → Update)

def live (n : Nat) :=
  valueAt D v f (D+n)=low ∧ opcode D f (D+n)=rotate

def alternative (n : Nat) :=
  steps (clear (passes (seed D v f) (6*slot D n)) (base D n)) (count D n 2)

def probe (n : Nat) :=
  replace (frame D (seed D v f) n 2) (base D n+32) false

theorem limited (n j : Nat)
    (u : j<base D n+32 ∨ base D n+32+2*count D n 2<j) :
    alternative D v f n j=seed D v f j := by
  have a : steps (passes (seed D v f) (count D n 2)) (count D n 2)=seed D v f :=
    cancel _ _
  conv => rhs;rw [← a]
  rw [alternative]
  apply local_steps
  intro i _ _
  rw [clear,replace,if_neg (by omega),count,passes_add]

theorem only (n j : Nat) (a : j<span D (n+1)) :
    frame D (alternative D v f n) n 2 j=probe D v f n j := by
  rw [timed _ _ _ _ _ a,alternative,reverse_cancel,clear,probe,replace,replace,
    timed _ _ _ _ _ a,count,passes_add]

theorem persistent (n t j : Nat) (a : j<base D n+32) :
    atTime (alternative D v f n) t j=atTime (seed D v f) t j := by
  rw [run_eq,run_eq]
  exact local_steps _ _ (fun _ _ _ => limited _ _ _ _ _ (.inl (by omega)))

theorem signal {n : Nat} (h : live D v f n) :
    let j := base D n+32
    frame D (seed D v f) n 0 j=false ∧
    frame D (seed D v f) n 2 j=true ∧
    frame D (alternative D v f n) n 2 j=false := by
  have a := active D v f (Nat.le_refl (D+n))
  rw [h.1,edge] at a
  have s : base D n+110≤span D (n+1) := wider D (Nat.le_succ n)
  have b : stamp D n 0≤stamp D n 2 := chronology D (Nat.le_refl _) (by unfold count;omega)
  have r := (executed D a n s).2.1
  dsimp only at r
  rw [frame,following,Nat.add_sub_of_le b] at r
  dsimp only
  rw [only _ _ _ _ _ (by omega),probe,replace,if_pos rfl]
  exact ⟨congrArg Pair.b a.read,r,rfl⟩

theorem stopped {n : Nat} (h : live D v f n) (k : Nat) (a : slot D n<k) :
    Entry (passes (alternative D v f n) (6*k)) (110*D+address k)
      zero (stream (shift (plan (f D)) k)) := by
  have e : eval (plan (f D)) (v D) (slot D n)=low := (generated D v f n).symm.trans h.1
  have u : plan (f D) (slot D n)=rotate := (op D f n).symm.trans h.2
  change slot D n+1≤k at a
  induction a with
  | refl =>
    have w := launches D v f (slot D n)
    rw [e,shifted,u] at w
    rw [show 6*(slot D n+1)=count D n 2+4 by unfold count;omega,passes_add,
      alternative,reverse_cancel,step_at,← Nat.add_assoc]
    exact diverted w
  | @step k a ih =>
    change slot D n+1≤k at a
    rw [shifted,show plan (f D) k=rotate by rw [plan,if_neg (show k≠0 by omega)]] at ih
    rw [Nat.mul_succ,passes_add,step_at,← Nat.add_assoc]
    have g := ih.transfer
    rw [action,show rotate zero=zero by rfl] at g
    exact g

theorem moving {n : Nat} (h : live D v f n) (k : Nat) (a : slot D n≤k) :
    eval (plan (f D)) (v D) k≠zero := by
  have e : eval (plan (f D)) (v D) (slot D n)=low := (generated D v f n).symm.trans h.1
  have u : plan (f D) (slot D n)=rotate := (op D f n).symm.trans h.2
  induction a with
  | refl => rw [e];decide
  | @step k a ih =>
    change slot D n≤k at a
    have b : plan (f D) k=rotate := by
      by_cases z : k=slot D n
      · rw [z,u]
      rw [plan,if_neg (show k≠0 by omega)]
    rw [eval,b]
    intro q
    apply ih
    rw [← loop (eval (plan (f D)) (v D) k),q]
    rfl

theorem records {n m : Nat} (h : live D v f n) (b : n<m) :
    ports (frame D (seed D v f) m 0) (base D m)≠zero ∧
    ports (frame D (alternative D v f n) m 0) (base D m)=zero := by
  have z := gap D n
  have w := ordered D (show n+1≤m by omega)
  have u : slot D n<slot D m := by omega
  have g := (active D v f (Nat.le_refl (D+m))).read
  rw [edge,generated] at g
  have c : base D m+40≤span D (m+1) := by
    have a := wider D (Nat.le_succ m)
    change base D m+110≤span D (m+1) at a
    omega
  rw [g]
  refine ⟨moving D v f h _ (Nat.le_of_lt u),?_⟩
  exact (read_ports c (timed D _ m 0)).trans (stopped D v f h _ u).read

theorem diagnostic {n : Nat} (h : live D v f n) :
    let z := atTime (probe D v f n) (stamp D (n+1) 0-stamp D n 2)
    ports z (base D (n+1))=zero := by
  have b := gap D n
  have a : stamp D n 2≤stamp D (n+1) 0 :=
    chronology D (by omega) (by unfold count;omega)
  have u (t j : Nat) (c : j<span D (n+1)) :
      atTime (probe D v f n) t j=atTime (frame D (alternative D v f n) n 2) t j := by
    rw [run_eq,run_eq]
    exact local_steps _ _ (fun _ _ _ => (only _ _ _ _ _ (by omega)).symm)
  have c : base D (n+1)+40≤span D (n+1) := by unfold base span cover;omega
  dsimp only
  rw [read_ports c (u _),frame,following,Nat.add_sub_of_le a]
  exact (records D v f h (Nat.lt_succ_self _)).2

theorem returns (a : v D=low) (b : f D=rotate) (r : Nat) : live D v f (3*r) := by
  have k (j : Nat) : opcode D f (D+j)=rotate := by
    rw [op,plan,b]
    split <;> rfl
  refine ⟨?_,k _⟩
  induction r with
  | zero =>
    rw [Nat.mul_zero,Nat.add_zero,(installed D v f (Nat.le_refl _)).1,a]
  | succ r ih =>
    have e (j : Nat) : valueAt D v f (D+(j+1))=rotate (valueAt D v f (D+j)) := by
      rw [← Nat.add_assoc,produced,k]
    rw [Nat.mul_succ,e,e,e,loop,ih]

end Rule30.Twin.Dual.Bank
