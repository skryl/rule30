import Rule30.QuickIslandsGrovePairs

/-! A pairwise stream comparison. No termination flag, final
command or designated last trial selects an answer. The same
detector continues to report the running parity after a first
mismatch. -/
namespace Rule30.Quick.Islands.Grove

def date (D : Layout) (d : Nat) (x : Pairs) (i : Nat) := fire D d (data x) (3*i+2)

def start (D : Layout) (d : Nat) (x : Pairs) := (code D).row (input d (data x))

def agrees (x : Pairs) (i : Nat) := (pair x i).1=(pair x i).2

theorem stream (D : Layout) (d : Nat) (x : Pairs) (t : Nat) :
    watch.fires (run (start D d x) t) ↔
      ∃ i<x.length,oddSoFar x (i+1)=true ∧ t=date D d x i := by
  rw [start,install,observe]
  constructor
  · rintro ⟨j,h,e⟩
    obtain ⟨i,l,rfl,a⟩ := (paired _ _).mp h
    exact ⟨i,l,a,e⟩
  rintro ⟨i,l,a,e⟩
  exact ⟨_,(paired _ _).mpr ⟨i,l,rfl,a⟩,e⟩

theorem consulted (D : Layout) (d : Nat) {x : Pairs} {i : Nat} (l : i<x.length) :
    let w := data x
    let p := D.plan (coded d w)
    p (write D d w (3*i))=toggle (pair x i).1 ∧
    p (write D d w (3*i+1))=toggle (pair x i).2 ∧
    p (test D d w (3*i+2))=inspect true := by
  have a := length_data x
  have b (v : Bool) : decide (digit v=.toggle)=v := by cases v <;> rfl
  dsimp only
  rw [(lines D d (by omega : 3*i<(data x).length)).1,(data_cells l).1,b,
    (lines D d (by omega : 3*i+1<(data x).length)).1,(data_cells l).2.1,b,
    (lines D d (by omega : 3*i+2<(data x).length)).2,(data_cells l).2.2]
  exact ⟨rfl,rfl,rfl⟩

theorem same_dates (D : Layout) (d : Nat) {x y : Pairs} (a : x.length=y.length) (i : Nat) :
    date D d x i=date D d y i :=
  scheduled D d (by rw [length_data,length_data,a]) _

theorem ordered_dates (D : Layout) (d : Nat) (x : Pairs) (i j : Nat) (a : i<j) :
    date D d x i<date D d x j := by
  have := step D d (data x) (3*i+2) (3*j+2) (by omega)
  unfold date; omega

theorem cancel (x : Pairs) (n : Nat) (a : ∀ i<n,agrees x i) : oddSoFar x n=false := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have g := a n (by omega)
    unfold agrees at g
    rw [oddSoFar,g,ih (fun _ h => a _ (by omega))]
    cases (pair x n).2 <;> rfl

theorem first (D : Layout) (d : Nat) {x : Pairs} {i : Nat}
    (l : i<x.length) (e : ∀ j<i,agrees x j) (b : ¬agrees x i) :
    watch.fires (run (start D d x) (date D d x i)) ∧
    ∀ t<date D d x i,¬watch.fires (run (start D d x) t) := by
  constructor
  · apply (stream _ _ _ _).mpr
    refine ⟨i,l,?_,rfl⟩
    rw [oddSoFar,cancel _ _ e]
    unfold agrees at b
    cases h : (pair x i).1 <;> cases q : (pair x i).2 <;> simp [h,q] at b ⊢
  intro t g h
  obtain ⟨j,a,p,rfl⟩ := (stream _ _ _ _).mp h
  rcases Nat.lt_trichotomy j i with u|u|u
  · rw [cancel _ _ (fun _ m => e _ (by omega))] at p
    contradiction
  · rw [u] at g;omega
  have := ordered_dates D d x i j u;omega

theorem constant (D : Layout) (d : Nat) (x : Pairs) :
    ¬watch.eventually (start D d x) ↔ ∀ i<x.length,agrees x i := by
  constructor
  · intro n i h
    have p (j : Nat) (l : j<x.length) : oddSoFar x (j+1)=false := by
      apply Bool.eq_false_iff.mpr
      exact fun m => n ⟨_,(stream _ _ _ _).mpr ⟨j,l,m,rfl⟩⟩
    have b := p i h
    have q : oddSoFar x i=false := by
      cases i with
      | zero => rfl
      | succ k => exact p k (by omega)
    rw [oddSoFar,q] at b
    unfold agrees
    cases a : (pair x i).1 <;> cases c : (pair x i).2 <;> simp [a,c] at b ⊢
  rintro e ⟨t,h⟩
  obtain ⟨i,l,p,g⟩ := (stream _ _ _ _).mp h
  rw [cancel _ _ (fun _ b => e _ (by omega))] at p
  contradiction

theorem source_constant (D : Layout) (d : Nat) (x : Pairs) :
    ¬Halts CTS.next target.marked (CTS.initial machine (input d (data x))) ↔
      ∀ i<x.length,agrees x i := by
  rw [←certificate D]
  exact constant _ _ _

end Rule30.Quick.Islands.Grove
