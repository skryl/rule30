import Rule30.PentaTempoDirectory

/-! Sum the costs in a scan. Only the size and wrap class matter. -/
namespace Rule30.Penta.Tempo
set_option Elab.async false
variable {α : Type}

def frameBill (S : List α) (b : Bool) := beltCost (rest S).length+rent S b+2975
def A (S : List α) := frameBill S true+frameBill S false+turnBill S

theorem wide (S : List α) : 20*F S ≤ A S := by rw [A,turnBill];omega

theorem positive (S : List α) : 7 ≤ A S := by rw [A,turnBill];omega

theorem tagLast (m : α → Bool) (x y : List α) (h : y≠[]) : tag m (x++y)=tag m y := by
  rw [tag,tag,List.getLast?_append]
  cases g : y.getLast? with
  | none => exact False.elim (h (List.getLast?_eq_none_iff.mp g))
  | some => rfl

theorem parallel (P u v x y : Tape) (a : send P 0 u=⟨0,x⟩)
    (b : send P 0 v=⟨0,y⟩) : send P 0 (u++v)=⟨0,x++y⟩ := by
  rw [send.append,a]
  change pre x (send P 0 v)=_
  rw [b];rfl

variable [DecidableEq α] (S : List α) (c : Controller α) (m : α → Bool)

theorem frameRun (l : Legal c) (d : Double c) (q : Bool) (a : α)
    (ha : a∈S) (ok : c.ok q a=true) :
    Flow (directory S c m) (home S q) (exit S c q a) (frame S c a)
      (code S c m (choice c a) (c.output q a)) (frameBill S (choice c a)) := by
  let P := directory S c m
  have f := sleeveRun P q _ _ (wireLen S c a)
  have b := sleeveRun P q _ _ (wireLen S c a).symm
  have x := (((f.join (issue S c m d q (choice c a) a ha)).join b).join
    (actionRun P S c l q a ok)).join (extra P S c q a)
  have t := (belt _ _ (wireLen S c a)).2
  have k : fee (rest S) (wire S c a)+rent S (choice c a)+fee (wire S c a) (rest S)+2970+5=
      frameBill S (choice c a) := by rw [frameBill];omega
  rw [k,List.nil_append,List.append_nil,List.append_nil,List.append_nil] at x
  exact x

def Filled (b : Bool) (n : Nat) (u : Tape) (x : List α) :=
  if b then
    send (directory S c m) 0 u=⟨0,tape S c x⟩ ∧
    cost (directory S c m) u=turnBill S*n ∧
    (n=0 → u=[] ∧ x=[]) ∧
    (0<n → x≠[] ∧ Suffix u (tag m x))
  else u=tape S c x

theorem filledNil (b : Bool) : Filled S c m b 0 [] [] := by
  cases b
  · exact rfl
  exact ⟨rfl,rfl,fun _=>⟨rfl,rfl⟩,fun h=>False.elim (Nat.lt_irrefl _ h)⟩

theorem filledCons {b : Bool} {n : Nat} {u : Tape} {y : List α}
    (x : List α) (e : x.length=2) (f : Filled S c m b n u y) :
    Filled S c m b (n+1) (code S c m b x++u) (x++y) := by
  cases b
  · have t : u=tape S c y := f
    rw [t]
    exact (tapeAdd S c x y).symm
  let P := directory S c m
  simp only [Filled,↓reduceIte] at f ⊢
  obtain ⟨g,h,z,r⟩ := f
  rw [tapeAdd]
  refine ⟨parallel _ _ _ _ _ (codeRun _ _ _ _ _) g,?_,by omega,?_⟩
  · rw [cost.add,codeCost _ _ _ _ _ e,h,Nat.mul_succ,Nat.add_comm]
  intro _
  have hx : x≠[] := by intro t;rw [t] at e;contradiction
  refine ⟨List.append_ne_nil_of_left_ne_nil hx _,?_⟩
  cases n with
  | zero =>
    obtain ⟨rfl,rfl⟩ := z rfl
    rw [List.append_nil,List.append_nil]
    exact codeEnd _ _ _ _ e
  | succ n =>
    obtain ⟨hy,j⟩ := r (Nat.succ_pos _)
    rw [tagLast _ _ _ hy]
    exact j.prepend _

variable {c}

theorem feed (all : ∀a,a∈S) (l : Legal c) (d : Double c)
    {b q r : Bool} {w x : List α} (h : Scan c b q w r x) :
    ∃u, Flow (directory S c m) (home S q) (home S r) (tape S c w) u
      (frameBill S b*w.length) ∧ Filled S c m b w.length u x := by
  induction h with
  | nil => exact ⟨[],Flow.blank _ _,filledNil _ _ _ _⟩
  | @cons a q w r x hw hr hv _ ih =>
    obtain ⟨u,t,g⟩ := ih
    have f := frameRun S c m l d q a (all a) hv
    simp only [choice,hw,hr,exit,↓reduceIte,Bool.not_false,Bool.and_true,Bool.false_eq_true] at f
    rw [tape,List.flatMap_cons,←tape,List.length_cons,Nat.mul_succ,Nat.add_comm]
    exact ⟨_,f.join t,filledCons _ _ _ _ (d q a) g⟩

end Rule30.Penta.Tempo
