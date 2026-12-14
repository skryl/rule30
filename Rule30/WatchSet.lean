import Rule30.WatchBanks

/-!
Finite-set checking with arbitrary upper words. At each tick the
next unseen bit may take either value. This overapproximation is
sufficient even when the initial prefix is shorter than the code.
-/
namespace Rule30.Watched.Control.Store.Banks

def compact : List Nat → List Nat
  | [] => []
  | a::as => let s := compact as
             if a∈s then s else a::s

theorem covered {x : Nat} {s : List Nat} (h : x∈s) : x∈compact s := by
  induction s with
  | nil => exact h
  | cons a s ih =>
    rw [compact]
    rcases List.mem_cons.mp h with rfl|b
    · split
      · assumption
      simp
    split
    · exact ih b
    exact List.mem_cons_of_mem _ (ih b)

def expand (n : Nat) (c : Bool) (s : List Nat) :=
  compact (s.flatMap (fun i => [tick c i%2^n,tick c (i+2^n)%2^n]))

theorem expanded {x n : Nat} {s : List Nat} (h : x%2^n∈s) (c : Bool) :
    tick c x%2^n∈expand n c s := by
  apply covered
  apply List.mem_flatMap.mpr
  refine ⟨_,h,?_⟩
  have a := Nat.mod_add_div (x%(2^n*2)) (2^n)
  rw [Nat.mod_mul_right_mod,Nat.mod_mul_right_div_self] at a
  rw [((initial x (n+1)).tick c).clip,Nat.pow_succ,←a]
  rcases (show x/2^n%2=0 ∨ x/2^n%2=1 by omega) with u|u <;> simp [u]

def check (n : Nat) (test : Nat → Bool) : List Bool → List Nat → Bool
  | [],s => s.all test
  | c::cs,s => (c || s.all (fun i => !i.testBit 0)) && check n test cs (expand n c s)

theorem certified {x n : Nat} {s : List Nat} {test : Nat → Bool} (bits tail : List Bool)
    (hn : 0<n) (h : x%2^n∈s) (a : check n test bits s=true) :
    Gap (build (tape (bits++tail)) x) bits.length (build (tape tail) (feed bits x)) ∧
      test (feed bits x%2^n)=true := by
  induction bits generalizing x s with
  | nil =>
    rw [check] at a
    exact ⟨Gap.refl _,List.all_eq_true.mp a _ h⟩
  | cons c cs ih =>
    rw [check,Bool.and_eq_true] at a
    have safe : c=false → x.testBit 0=false := by
      intro hc
      have e := a.1
      simp only [hc,Bool.false_or,List.all_eq_true,Bool.not_eq_true'] at e
      exact (initial x n 0 hn).trans (e _ h)
    obtain ⟨u,v⟩ := ih (expanded h c) a.2
    rw [List.cons_append,tape,List.length_cons,Nat.add_comm,feed]
    exact ⟨(Gap.single _ _ _ safe).trans u,v⟩

def seeds (m q : Bool) := (roots m).filter (fun i => payload m i==q)

variable {m q : Bool} {x : Nat}

theorem Tagged.seeds (h : Tagged x m q) : x%2^(width m)∈Banks.seeds m q := by
  have p := match_payload (initial x (width m)) (by have := lower m;omega) m
  exact List.mem_filter.mpr ⟨h.ok,beq_iff_eq.mpr (p.symm.trans h.bit)⟩

theorem Tagged.checked (h : Tagged x m q) {test : Nat → Bool} (cs ps : List Nat)
    (a : check (width m) test (plan cs) (Banks.seeds m q)=true) :
    Gap (launch (cs++ps) x) (plan cs).length (launch ps (feed (plan cs) x)) ∧
    test (feed (plan cs) x%2^(width m))=true := by
  rw [launch,show plan (cs++ps)=plan cs++plan ps by simp [plan]]
  exact certified (plan cs) (plan ps) (by have := lower m;omega) h.seeds a

end Rule30.Watched.Control.Store.Banks
