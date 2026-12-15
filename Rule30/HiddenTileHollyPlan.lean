import Rule30.HiddenTileHollyKey

/-! Compile a function by fixing one input at a time. When a
value is already assigned to a previous input, merge into it.
Otherwise exchange two values. No earlier assignment changes. -/
namespace Rule30.HiddenTile.Holly

def used (g : Map) (i b : Value) : Bool := (List.finRange 8).any fun j => decide (j.val<i.val ∧ g j=b)
def update (f g : Map) (i : Value) : Map :=
  fun s => mix (g i) (f i) (used g i (f i)) (g s)
def routeKey (f g : Map) (i : Value) := key (g i) (f i) (used g i (f i))
def stage (f : Map) : Nat → Map
  | 0 => id
  | n+1 => if h : n<8 then update f (stage f n) ⟨n,h⟩ else stage f n
def plan (f : Map) : Nat → Code
  | 0 => []
  | n+1 => if h : n<8 then plan f n ++ routeKey f (stage f n) ⟨n,h⟩ else plan f n

def Valid (f g : Map) (n : Nat) :=
  (∀i : Value,i.val<n → g i=f i) ∧
  ∀i j : Value,n≤i.val → g i=g j → i=j

variable {f g : Map} {i : Value} {n : Nat}

theorem yes : used g i (f i)=true ↔ ∃j : Value,j.val<i.val ∧ g j=f i := by simp [used,show ∀j : Value,j ∈ List.finRange 8 by decide]

theorem Valid.next (u : Valid f g i.val) : Valid f (update f g i) (i.val+1) := by
  constructor
  · intro j l
    by_cases e : j=i
    · subst j;simp [update,mix]
    have a : i≠j := Ne.symm e
    have d : g j≠g i := fun z => a (u.2 _ _ (Nat.le_refl _) z.symm)
    have r : j.val<i.val := by have z : j.val≠i.val := fun p => e (Fin.ext p);omega
    rw [update,mix,if_neg d,if_neg,u.1 j r]
    intro q
    have c : used g i (f i)=true := yes.mpr ⟨j,r,q.1⟩
    simp [c] at q
  intro j k l eq
  by_cases h : used g i (f i)=true
  · obtain ⟨m,r,p⟩ := yes.mp h
    have a : g j≠g i := fun z => by have := u.2 _ _ (by omega : i.val≤j.val) z;subst j;omega
    have b : g j≠f i := fun z => by have := u.2 _ _ (by omega : i.val≤j.val) (z.trans p.symm);subst j;omega
    simp only [update,mix,h,Bool.not_true,Bool.false_eq_true,and_false,if_false,if_neg a] at eq
    split at eq
    · contradiction
    exact u.2 _ _ (by omega) eq
  have inv : ∀a b z : Value,mix a b false (mix a b false z)=z := by decide
  rw [update,update,Bool.eq_false_iff.mpr h] at eq
  have s := congrArg (mix (g i) (f i) false) eq
  rw [inv,inv] at s
  exact u.2 _ _ (by omega) s

theorem valid (f : Map) (l : n≤8) : Valid f (stage f n) n := by
  induction n with
  | zero => exact ⟨fun _ l => False.elim (by omega),fun _ _ _ e => e⟩
  | succ n ih =>
    rw [stage,dif_pos (by omega)]
    exact Valid.next (i:=⟨n,by omega⟩) (ih (by omega))

theorem done (f : Map) (i : Value) : stage f 8 i=f i := (valid f (Nat.le_refl 8)).1 i i.isLt

theorem planned (f : Map) (i : Value) (l : n≤8) :
    cost (plan f n)=99*n ∧ apply (plan f n) (entry i)=entry (stage f n i) := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    obtain ⟨a,b⟩ := ih (by omega)
    rw [plan,dif_pos (by omega),cost.add,a,routeKey,key.cost,apply.add,b,key.act,stage,
      dif_pos (by omega),Nat.mul_succ]
    exact ⟨rfl,rfl⟩

end Rule30.HiddenTile.Holly
