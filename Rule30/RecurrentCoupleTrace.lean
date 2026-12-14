import Rule30.RecurrentCouplePatch

/-!
Through every later checkpoint the old records remain readable
and new records are produced. The same holds after replacing
arbitrarily many older records in a comparison copy.
-/
namespace Rule30.Recurrent.Couple

def panel (p : Pair) (n : Nat) := row (input p) sparse n

def advanceMany (x : Row) (n : Nat) : Nat → Row
  | 0 => x
  | r+1 => wait (advanceMany x n r) (n+r)

theorem origin (p : Pair) : Archive (input p) 0 := by
  have active : Shield (localRow (input p) 0) (route 0) := by
    rw [show localRow (input p) 0 = input p by
      funext j;change input p (j-19*↑(0:Nat)) = _;simp]
    exact (begin p).shield
  refine ⟨blank _,active,?_⟩
  intro i le
  have : i=0 := by omega
  subst i
  exact active.readable

theorem later_panel (p : Pair) (n : Nat) : panel p (n+1) = wait (panel p n) n := by
  rw [panel,row,increment,Ruler.add]
  rfl

theorem first_panel (p : Pair) : panel p 0 = input p := by
  rw [panel,row,start,Ruler.origin]

theorem actual (p : Pair) (n r : Nat) : advanceMany (panel p n) n r = panel p (n+r) := by
  induction r with
  | zero => rfl
  | succ r ih => rw [advanceMany,ih,show n+(r+1)=n+r+1 by omega,later_panel]

theorem operated (p : Pair) (n : Nat) : Archive (panel p n) n := by
  induction n with
  | zero => rw [first_panel];exact origin p
  | succ n ih => rw [later_panel];exact ih.step.1

variable {x : Row} {n : Nat}

theorem Archive.later (a : Archive x n) (r : Nat) : Archive (advanceMany x n r) (n+r) := by
  induction r with
  | zero => exact a
  | succ r ih => exact ih.step.1

theorem Archive.survives (a : Archive x n) (r i : Nat) (le : i ≤ n) :
    record (advanceMany x n r) i = record x i := by
  induction r with
  | zero => rfl
  | succ r ih => rw [advanceMany,(a.later r).keep i (by omega),ih]

theorem Archive.current (a : Archive x n) (r : Nat) :
    record (advanceMany x n r) (n+r) = state (record x n) r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [advanceMany,show n+(r+1)=n+r+1 by omega,(a.later r).step.2,ih,state]

theorem nested (x : Row) (n r t : Nat) :
    advanceMany x n (r+t) = advanceMany (advanceMany x n r) (n+r) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [← Nat.add_assoc,advanceMany,ih,advanceMany,← Nat.add_assoc]

theorem Archive.new (a : Archive x n) (r k : Nat) (le : k ≤ r) :
    record (advanceMany x n r) (n+k) = state (record x n) k := by
  obtain ⟨t,rfl⟩ : ∃ t, r=k+t := ⟨r-k,by omega⟩
  rw [nested,(a.later k).survives _ _ (Nat.le_refl _),a.current]

theorem unedited (p : Pair) (n i : Nat) (le : i ≤ n) :
    record (panel p n) i = state p i := by
  have a := (operated p i).survives (n-i) i (Nat.le_refl _)
  rw [actual,Nat.add_sub_of_le le] at a
  exact a.trans (contact p sparse i).2

theorem simultaneous (p : Pair) (n i : Nat) (le : i ≤ n) :
    let y := panel p n
    pair y (location i) = state p i ∧
    Ruler.frame y 37 (far i) = !(law (state p i)) := by
  have a := unedited p n i le
  have r := ((operated p n).read i le).2
  rw [a] at r
  rw [address] at a
  exact ⟨a,r⟩

theorem reprogrammed (p : Pair) (d : Nat → Pair) (n r : Nat) :
    let y := advanceMany (replace (panel p n) n d) n r
    (∀ i ≤ n, pair y (location i) = d i ∧
      Ruler.frame y 37 (far i) = !(law (d i))) ∧
    (∀ k ≤ r, pair y (location (n+k)) = state (d n) k ∧
      Ruler.frame y 37 (far (n+k)) = !(law (state (d n) k))) := by
  have a := (operated p n).replaced d
  have b := a.later r
  constructor
  · intro i le
    have u := a.survives r i le
    rw [read_replace _ _ _ le] at u
    have z := (b.read i (by omega)).2
    rw [u] at z
    rw [address] at u
    exact ⟨u,z⟩
  · intro k le
    have u := a.new r k le
    rw [read_replace _ _ _ (Nat.le_refl _)] at u
    have z := (b.read (n+k) (by omega)).2
    rw [u] at z
    rw [address] at u
    exact ⟨u,z⟩

theorem alternates (p : Pair) (k : Nat) :
    state p (k+2) = source (!(law (state p k))) := by
  rw [state,state]
  simp [source,law]

end Rule30.Recurrent.Couple
