import Rule30.Quad.ReachRecords

/-!
A single diagnostic copy can pass one difference down a chosen path
by suppressing side effects. A command restores at most eight nearby
sites to their ordinary values. It never writes sites at or below 1
and never overwrites the site it keeps. The same command list applied
without the initial difference has no effect.
-/
namespace Rule30.Quad.Reach.Test

abbrev Program := List (Option Int)

def applies (keep j : Int) := 1<j ∧ j≠keep ∧ keep-4≤j ∧ j≤keep+4

instance (keep j : Int) : Decidable (applies keep j) := by
  unfold applies
  infer_instance

def restore (base y : Row) (keep : Int) : Row :=
  fun j => if applies keep j then base j else y j

def applyOne (base y : Row) : Option Int → Row
  | none => y
  | some keep => restore base y keep

def trial (x : Row) (s : Nat) (y : Row) : Program → Row
  | [] => y
  | a::l => trial x (s+1) (applyOne (run x (s+1)) (step y) a) l

def Goes (x : Row) (s : Nat) (y : Row) (t : Nat) (z : Row) :=
  ∃ l : Program, s+l.length=t ∧ trial x s y l=z

variable {x y z w : Row} {s t u n : Nat} {a b r : Int}

theorem suppressed (x y : Row) (c : Option Int) (j : Int)
    (change : applyOne x y c j≠y j) :
    applyOne x y c j=x j ∧ ∃ a, c=some a ∧ applies a j := by
  cases c with
  | none => exact (change rfl).elim
  | some a =>
    refine ⟨?_,a,rfl,?_⟩
    · rw [applyOne,restore]
      split
      · rfl
      rename_i h
      exact (change (by simp [applyOne,restore,h])).elim
    by_cases e : applies a j
    · exact e
    exact (change (by simp [applyOne,restore,e])).elim

theorem fixed (x y : Row) (k j : Int) (h : j≤1 ∨ j=k) :
    restore x y k j=y j := by
  exact if_neg (by unfold applies;omega)

theorem ordinary (x : Row) (s : Nat) (l : Program) :
    trial x s (run x s) l=run x (s+l.length) := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih =>
    have e : applyOne (run x (s+1)) (step (run x s)) a=run x (s+1) := by
      cases a with
      | none => rfl
      | some i =>
        funext j
        rw [applyOne,restore]
        split <;> rfl
    rw [trial,e,ih,List.length_cons,show s+1+l.length=s+(l.length+1) by omega]

theorem append (x : Row) (s : Nat) (y : Row) (l m : Program) :
    trial x s y (l++m)=trial x (s+l.length) (trial x s y l) m := by
  induction l generalizing s y with
  | nil => rfl
  | cons a l ih =>
    rw [List.cons_append,trial,ih,trial,List.length_cons,
      show s+1+l.length=s+(l.length+1) by omega]

theorem Goes.thenTest (p : Goes x s y t z) (q : Goes x t z u w) : Goes x s y u w := by
  obtain ⟨l,e,rfl⟩ := p
  obtain ⟨m,r,rfl⟩ := q
  exact ⟨l++m,by rw [List.length_append];omega,by rw [append,e]⟩

theorem Goes.delay (p : Goes (run x u) s y t z) : Goes x (u+s) y (u+t) z := by
  have e (s : Nat) (y : Row) (l : Program) :
      trial x (u+s) y l=trial (run x u) s y l := by
    induction l generalizing s y with
    | nil => rfl
    | cons a l ih =>
      rw [trial,trial,show u+s+1=u+(s+1) by omega,run_add x u,ih]
  obtain ⟨l,h,rfl⟩ := p
  exact ⟨l,by omega,e _ _ _⟩

theorem Goes.here (x : Row) (s : Nat) (y : Row) : Goes x s y s y := ⟨[],rfl,rfl⟩

theorem Goes.command (x : Row) (s : Nat) (y : Row) (a : Option Int) :
    Goes x s y (s+1) (applyOne (run x (s+1)) (step y) a) := ⟨[a],rfl,rfl⟩

theorem Goes.wait (x : Row) (s : Nat) (y : Row) (n : Nat) :
    Goes x s y (s+n) (run y n) := by
  induction n with
  | zero => exact .here _ _ _
  | succ n ih => exact ih.thenTest (.command x (s+n) _ none)

theorem outside (x : Row) (a j : Int) (h : j<a-↑n ∨ a+↑n<j) :
    run (flip x a) n j=run x n j := by
  induction n generalizing j with
  | zero => exact if_neg (by omega)
  | succ n ih =>
    rw [run,run,step,step,ih _ (by omega),ih _ (by omega),ih _ (by omega)]

/-- One difference at the source, one difference at the destination.
No other difference survives this command. -/
theorem pass (before : s<t) (len : t≤s+3)
    (near : b-1≤a ∧ a≤b+1) (high : 1+(t:Int)-s<a)
    (active : run (flip (run x s) a) (t-s) b≠run x t b) :
    Goes x s (flip (run x s) a) t (flip (run x t) b) := by
  let y := flip (run x s) a
  have z := Goes.wait x s y (t-s-1)
  have e := z.thenTest (.command _ _ _ (some b))
  rw [show s+(t-s-1)+1=t by omega,applyOne,←run,
    show (t-s-1).succ=t-s by omega] at e
  have g : restore (run x t) (run y (t-s)) b=flip (run x t) b := by
    funext j
    by_cases p : j=b
    · subst j
      rw [fixed _ _ _ _ (.inr rfl),flip,if_pos rfl]
      unfold y
      cases h : run x t b <;> cases q : run (flip (run x s) a) (t-s) b <;> simp_all
    rw [restore,flip,if_neg p]
    split
    · rfl
    rename_i q
    unfold applies at q
    unfold y
    rw [outside _ _ _ (by omega),←run_add,Nat.add_sub_of_le (by omega)]
  rw [g] at e
  exact e

theorem along (p : Path x s a t b) (high : 5≤b) :
    Goes x s (flip (run x s) a) t (flip (run x t) b) := by
  induction p with
  | start => exact .here _ _ _
  | push _ h ih =>
    have := h.position
    have := h.duration
    exact (ih (by omega)).thenTest (pass h.before h.duration (by omega) (by omega) h.active)

end Rule30.Quad.Reach.Test
