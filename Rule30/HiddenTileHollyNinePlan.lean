import Rule30.HiddenTileHollyNineKey

/-! Compile a function by fixing one input at a time. When a
value is already assigned to a previous input, merge into it.
Otherwise exchange two values. No earlier assignment changes. -/
namespace Rule30.HiddenTile.Holly.Home.Nine

def used (g : Mapping) (i b : Phase) : Bool := (List.finRange 9).any fun j => decide (j.val<i.val ∧ g j=b)
def update (f g : Mapping) (i : Phase) : Mapping :=
  fun s => mix (g i) (f i) (used g i (f i)) (g s)
def routeKey (f g : Mapping) (i : Phase) := key (g i) (f i) (used g i (f i))
def stage (f : Mapping) : Nat → Mapping
  | 0 => id
  | n+1 => if h : n<9 then update f (stage f n) ⟨n,h⟩ else stage f n
def plan (f : Mapping) : Nat → List Nat
  | 0 => []
  | n+1 => if h : n<9 then plan f n ++ routeKey f (stage f n) ⟨n,h⟩ else plan f n

def Valid (f g : Mapping) (n : Nat) :=
  (∀i : Phase,i.val<n → g i=f i) ∧
  ∀i j : Phase,n≤i.val → g i=g j → i=j

variable {f g : Mapping} {i : Phase} {n : Nat}

theorem yes : used g i (f i)=true ↔ ∃j : Phase,j.val<i.val ∧ g j=f i := by simp [used,show ∀j : Phase,j ∈ List.finRange 9 by decide]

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
  have inv : ∀a b z : Phase,mix a b false (mix a b false z)=z := by decide
  rw [update,update,Bool.eq_false_iff.mpr h] at eq
  have s := congrArg (mix (g i) (f i) false) eq
  rw [inv,inv] at s
  exact u.2 _ _ (by omega) s

theorem valid (f : Mapping) (l : n≤9) : Valid f (stage f n) n := by
  induction n with
  | zero => exact ⟨fun _ l => False.elim (by omega),fun _ _ _ e => e⟩
  | succ n ih =>
    rw [stage,dif_pos (by omega)]
    exact Valid.next (i:=⟨n,by omega⟩) (ih (by omega))

theorem done (f : Mapping) (i : Phase) : stage f 9 i=f i := (valid f (Nat.le_refl 9)).1 i i.isLt

theorem planned (f : Mapping) (i : Phase) (l : n≤9) :
    (plan f n).length=11*n ∧ quiet (plan f n)=true ∧ exec (plan f n) i=stage f n i := by
  induction n with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨a,b,c⟩ := ih (by omega)
    rw [plan,dif_pos (by omega),List.length_append,a,routeKey,key.size,seq,c,key.act,stage,
      dif_pos (by omega),Nat.mul_succ]
    refine ⟨rfl,?_,rfl⟩
    rw [quiet,List.all_append,Bool.and_eq_true]
    exact ⟨b,key.quiet _ _ _⟩

theorem complete (f : Mapping) (i : Phase) :
    (plan f 9).length=99 ∧ quiet (plan f 9)=true ∧ exec (plan f 9) i=f i := by
  have e := planned f i (Nat.le_refl 9)
  rwa [done] at e

end Rule30.HiddenTile.Holly.Home.Nine
