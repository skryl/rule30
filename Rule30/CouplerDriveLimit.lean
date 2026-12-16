import Rule30.CouplerDriveRank

/-! The limit of an unbounded family of compatible half-line
prefixes can be taken without any computability assumption. -/
namespace Rule30.Coupler.Wicket.Cell.Drive.Graph

set_option maxRecDepth 4096
set_option maxHeartbeats 420000
set_option Elab.async false

abbrev Test := Nat → Bool → Prop
def accepts (p : Test) (n : Nat) (y : Half) :=
  ∀t<n,p (t%22) (evolve y t 0)
def acceptsAll (p : Test) (y : Half) := ∀t,p (t%22) (evolve y t 0)
def agrees (n : Nat) (u v : Half) := ∀i<n,u i=v i
def dense (p : Test) (n : Nat) (u : Half) :=
  ∀k,∃v,accepts p k v ∧ agrees n u v

variable {p : Test} {n m t : Nat} {u v : Half}

theorem cone (e : agrees n u v) {i : Nat} (l : i+t<n) :
    evolve u t i=evolve v t i := by
  induction t generalizing i with
  | zero => exact e i l
  | succ t ih =>
    cases i with
    | zero =>
      rw [evolve,evolve,update,update,ih (i:=0) (by omega),ih (i:=1) (by omega)]
    | succ i =>
      rw [evolve,evolve,update,update,ih (i:=i) (by omega),ih (i:=i+1) (by omega),
        ih (i:=i+2) (by omega)]

def extend (u : Half) (n : Nat) (b : Bool) : Half :=
  fun j => if j=n then b else u j

theorem longer (d : dense p n u) :
    ∃v,dense p (n+1) v ∧ agrees n u v := by
  have a (b : Bool) : agrees n u (extend u n b) := by
    intro i l
    rw [extend,if_neg (by omega)]
  have b (z : Bool) (y : Half) (g : agrees n u y) (e : y n=z) :
      agrees (n+1) (extend u n z) y := by
    intro i l
    by_cases w : i=n
    · rw [extend,if_pos w,w,e]
    rw [extend,if_neg w,g _ (by omega)]
  by_cases q : dense p (n+1) (extend u n false)
  · exact ⟨_,q,a false⟩
  refine ⟨_,?_,a true⟩
  unfold dense at q
  obtain ⟨s,f⟩ := Classical.not_forall.mp q
  intro k
  obtain ⟨y,h,g⟩ := d (max s k)
  refine ⟨y,fun i l => h _ (by omega),b _ _ g ?_⟩
  cases e : y n with
  | true => rfl
  | false => exact False.elim (f ⟨y,fun i l => h _ (by omega),b _ _ g e⟩)

noncomputable def chain (d : ∀n,∃u,accepts p n u) :
    (n : Nat) → {u : Half // dense p n u}
  | 0 => ⟨fun _ => false,by
      intro k
      obtain ⟨u,w⟩ := d k
      exact ⟨u,w,fun _ l => False.elim (by omega)⟩⟩
  | n+1 => ⟨Classical.choose (longer (chain d n).property),
      (Classical.choose_spec (longer (chain d n).property)).1⟩

theorem nested (d : ∀n,∃u,accepts p n u) (l : n≤m) :
    agrees n (chain d n).val (chain d m).val := by
  induction m with
  | zero => rw [show n=0 by omega];intro _ _;rfl
  | succ m ih =>
    by_cases b : n=m+1
    · rw [b];intro _ _;rfl
    intro i e
    rw [ih (by omega) i e]
    rw [chain]
    exact (Classical.choose_spec (longer (chain d m).property)).2 i (by omega)

theorem compact (d : ∀n,∃u,accepts p n u) : ∃u,acceptsAll p u := by
  let y := fun i => (chain d (i+1)).val i
  refine ⟨y,?_⟩
  intro t
  obtain ⟨v,s,w⟩ := (chain d (t+1)).property (t+1)
  have g : agrees (t+1) y v := by
    intro i l
    rw [←w i l]
    exact nested d (by omega : i+1≤t+1) i (by omega)
  rw [cone g (by omega)]
  exact s _ (by omega)

end Rule30.Coupler.Wicket.Cell.Drive.Graph
