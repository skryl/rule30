import Rule30.CompassTrimDilute

/-!
With a common phase increment and a singleton production per
color, each position evolves independently on a pair of phases.
No scan outside that nine-state system is needed.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Trim

open Triad
variable {T : Table} {d p q : P} {x : State} {w : Word} {n : Nat}

def Single (T : Table) := ∀ i : P, i≠2 → (T.rule i).length=1

def Uniform (T : Table) (d : P) := ∀ i : P, i≠2 → T.move i=d

def advance (d : P) : Nat → P
  | 0 => 0
  | n+1 => d+advance d n

def labels (d : P) : P → Word → List Triad.Pair
  | _, [] => []
  | p, a::w => (p,a)::labels d (p+d) w

def action (T : Table) (offset : P) (z : Triad.Pair) : Triad.Pair :=
  (z.1+offset,(child T z.1 z.2).headD 2)

theorem size (s : Single T) (c : Clear w) (p : P) :
    (out T p w).length=w.length := by
  induction w generalizing p with
  | nil => rfl
  | cons i w ih =>
    rw [one] at c
    rw [out,List.length_append,area,s _ c.1,ih c.2,List.length_cons,Nat.add_comm]

theorem singleWord (s : Single T) {i : P} (k : i≠2) (p : P) :
    ∃ a, child T p i=[a] := by
  have h := (area T p i).trans (s _ k)
  exact List.length_eq_one_iff.mp h

theorem delta (u : Uniform T d) (c : Clear w) (p : P) :
    finish T p w=p+advance d w.length := by
  induction w generalizing p with
  | nil => exact (addZero _).symm
  | cons a w ih =>
    rw [one] at c
    rw [finish,u _ c.1,ih c.2,List.length_cons,advance,shift]

theorem listed (s : Single T) (u : Uniform T d) (c : Clear w) (p q : P) :
    labels d (p+q) (out T p w)=(labels d p w).map (action T q) := by
  induction w generalizing p with
  | nil => rfl
  | cons a w ih =>
    rw [one] at c
    obtain ⟨i,e⟩ := singleWord s c.1 p
    have z : p+q+d=p+d+q := (by decide : ∀ p q d : P, p+q+d=p+d+q) _ _ _
    rw [out,u _ c.1,e,List.singleton_append,labels,z,ih c.2,labels,List.map_cons]
    simp only [action,e,List.headD_cons]

theorem high (d p : P) (w : Word) :
    (2:P)∈w ↔ ∃ a∈labels d p w, a.2=2 := by
  induction w generalizing p with
  | nil => simp [labels]
  | cons a w ih =>
    rw [List.mem_cons,ih (p+d),labels]
    simp [eq_comm (a:=(2:P))]

theorem culprit (s : Single T) (u : Uniform T d) (h : First T x n) :
    let f := action T (advance d x.2.length)
    ∃ a∈labels d x.1 x.2, (iterateSource f a n).2=2 ∧
      ∀ j<n, (iterateSource f a j).2≠2 := by
  induction n generalizing x with
  | zero =>
    rw [First] at h
    obtain ⟨a,m,e⟩ := (high d x.1 _).mp h
    exact ⟨a,m,e,fun i hi => False.elim (Nat.not_lt_zero _ hi)⟩
  | succ n ih =>
    rw [First] at h
    obtain ⟨a,m,e,v⟩ := ih h.2
    have eq : (Triad.step T x).2.length=x.2.length := size s h.1 _
    rw [eq] at e v
    change a∈labels d (finish T x.1 x.2) (out T x.1 x.2) at m
    rw [delta u h.1,listed s u h.1] at m
    obtain ⟨b,q,rfl⟩ := List.mem_map.mp m
    refine ⟨b,q,e,?_⟩
    intro j l
    cases j with
    | zero => exact fun g => h.1 ((high d x.1 _).mpr ⟨b,q,g⟩)
    | succ j => exact v j (by omega)

theorem distinct (y z : Triad.Pair) (e : pairCode y=pairCode z) : y=z := by
  rcases y with ⟨a,b⟩
  rcases z with ⟨c,d⟩
  revert a b c d;decide

theorem constant (s : Single T) (u : Uniform T d) (h : First T x n) : n<9 := by
  obtain ⟨a,_,r,v⟩ := culprit s u h
  by_cases k : 9≤n
  · have g := finiteTest (f:=action T (advance d x.2.length)) (x:=a)
      pairCode 9 (by intro z;unfold pairCode;omega) distinct (fun z => z.2≠2)
      (fun i hi => v i (by omega)) n
    exact False.elim (g r)
  omega

end Rule30.Rotor.Front.Pair.Compass.Trim
