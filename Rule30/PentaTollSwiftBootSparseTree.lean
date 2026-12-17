import Rule30.PentaTollSwiftBootSparse

/-! A bounded search with no need to list a full radius in advance.
At a failed node, take its earliest failed test. Any passing extension
must put its least new site below that test's own candidate-dependent
bound. Sites are visited in increasing order along a branch. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Sparse.Tree
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1700000

structure Model where
  pass : List Nat → Nat → Bool
  reach : Nat → List Nat → Nat
  down : Down (fun s n=>pass s n=true)
  adapt : ∀n s t,(∀i,i<reach n s → (i∈s ↔ i∈t)) → (pass s n=true ↔ pass t n=true)

def any (f : Nat → Bool) : Nat → Nat → Bool
  | _,0 => false
  | a,d+1 => f a || any f (a+1) d

theorem any_iff (f : Nat → Bool) (a d : Nat) :
    any f a d=true ↔ ∃i,a≤i ∧ i<a+d ∧ f i=true := by
  induction d generalizing a with
  | zero => simp [any];intro x l h;omega
  | succ d ih =>
    rw [any,Bool.or_eq_true,ih]
    constructor
    · rintro (u|⟨i,l,r,v⟩)
      · exact ⟨_,Nat.le_refl _,by omega,u⟩
      exact ⟨i,by omega,by omega,v⟩
    rintro ⟨i,l,r,v⟩
    by_cases e : i=a
    · exact Or.inl (e ▸ v)
    exact Or.inr ⟨i,by omega,by omega,v⟩

namespace Model
variable (m : Model)

def failure (s : List Nat) : Nat → Nat
  | 0 => 0
  | n+1 => if m.pass s n then n+1 else failure s n

theorem first {s : List Nat} {n : Nat} (h : ¬m.pass s n=true) :
    m.failure s n≤n ∧ ¬m.pass s (m.failure s n)=true ∧
      ∀k,k<m.failure s n → m.pass s k=true := by
  induction n with
  | zero => exact ⟨Nat.le_refl _,h,by simp [failure]⟩
  | succ n ih =>
    rw [failure]
    split
    · rename_i z
      exact ⟨Nat.le_refl _,h,fun k l=>m.down s k n (by omega) z⟩
    rename_i z
    obtain ⟨e,f,g⟩ := ih z
    exact ⟨by omega,f,g⟩

def width (n a : Nat) (s : List Nat) := m.reach (m.failure s n) s-a

def examine (n : Nat) : Nat → Nat → List Nat → Bool
  | 0,_,s => m.pass s n
  | b+1,a,s => m.pass s n ||
      any (fun i=>examine n b (i+1) (i::s)) a (m.width n a s)

def Extend (n b a : Nat) (s : List Nat) :=
  ∃w : List Nat,w.length≤b ∧ (∀i,i∈w → a≤i) ∧ m.pass (w++s) n=true

variable {s : List Nat} {n b a : Nat}

theorem child (h : ¬m.pass s n=true) (g : m.Extend n (b+1) a s) :
    ∃i,a≤i ∧ i<a+m.width n a s ∧ m.Extend n b (i+1) (i::s) := by
  obtain ⟨w,l,bound,p⟩ := g
  have d : m.pass (w++s) (m.failure s n)=true := m.down _ _ _ (m.first h).1 p
  have hit : ∃i,i∈w ∧ i<m.reach (m.failure s n) s := by
    apply Classical.byContradiction
    intro miss
    apply (m.first h).2.1
    refine (m.adapt _ s (w++s) ?_).mpr d
    intro i e
    simp [show i∉w from fun r=>miss ⟨i,r,e⟩]
  obtain ⟨k,u,r⟩ := hit
  obtain ⟨i,f⟩ : ∃i,w.min?=some i := Option.isSome_iff_exists.mp (List.isSome_min?_of_mem u)
  obtain ⟨v,z⟩ := List.min?_eq_some_iff'.mp f
  have low := bound i v
  have hi := z k u
  let tail := w.filter (fun j=>decide (i<j))
  have len : tail.length<w.length := List.length_filter_lt_length_iff_exists.mpr ⟨i,v,by simp⟩
  refine ⟨i,low,by unfold width;omega,tail,by omega,?_,?_⟩
  · intro j t
    exact of_decide_eq_true (List.mem_filter.mp t).2
  refine (m.adapt _ (w++s) _ ?_).mp p
  intro j _
  simp only [List.mem_append,List.mem_cons,tail,List.mem_filter,decide_eq_true_eq]
  by_cases e : j=i
  · subst j;simp [v]
  constructor
  · rintro (t|t)
    · have := z j t
      exact Or.inl ⟨t,by omega⟩
    exact Or.inr (Or.inr t)
  rintro (⟨t,_⟩|p|t)
  · exact Or.inl t
  · contradiction
  exact Or.inr t

theorem extend (i : Nat) (l : a≤i) (g : m.Extend n b (i+1) (i::s)) :
    m.Extend n (b+1) a s := by
  obtain ⟨w,k,u,p⟩ := g
  refine ⟨w++[i],by simp;omega,?_,?_⟩
  · intro j t
    rcases List.mem_append.mp t with e|e
    · have := u j e;omega
    rw [List.mem_singleton.mp e];exact l
  rw [List.append_assoc]
  exact p

theorem exactSearch (n b a : Nat) (s : List Nat) : m.examine n b a s=true ↔ m.Extend n b a s := by
  induction b generalizing a s with
  | zero =>
    constructor
    · intro h;exact ⟨[],Nat.le_refl _,by simp,h⟩
    rintro ⟨w,l,_,p⟩
    rw [List.eq_nil_of_length_eq_zero (by omega : w.length=0),List.nil_append] at p
    exact p
  | succ b ih =>
    rw [examine,Bool.or_eq_true,any_iff]
    constructor
    · rintro (p|⟨i,l,_,q⟩)
      · exact ⟨[],Nat.zero_le _,by simp,p⟩
      exact m.extend _ l ((ih _ _).mp q)
    intro g
    by_cases h : m.pass s n=true
    · exact Or.inl h
    obtain ⟨i,l,r,t⟩ := m.child h g
    exact Or.inr ⟨i,l,r,(ih _ _).mpr t⟩

theorem root (n b : Nat) :
    m.examine n b 0 []=true ↔ ∃s : List Nat,s.length≤b ∧ m.pass s n=true := by
  simp [exactSearch,Extend]

theorem compact (q : Local (fun s n=>m.pass s n=true)) (b : Nat) :
    (∀n,m.examine n b 0 []=true) ↔
      ∃s : List Nat,s.length≤b ∧ ∀n,m.pass s n=true := by
  simp only [root]
  exact fixed m.down q b

end Model
end Rule30.Penta.Toll.Swift.Hold.Boot.Sparse.Tree
