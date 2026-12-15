import Rule30.TwoReachPoolBounds

/-!
Check consistency separately at each source label. Only the one-row
instruction alphabet is enumerated. Feasibility uses no full table,
input pair, trajectory, or terminal halt requirement.
-/
namespace Rule30.Two.Reach.Pool
open Paths (Atom Path beginAt)
open Ray (Label State Table)

variable {α β γ : Type} {m : Nat}

def cross (s : List α) (t : List β) (f : α → β → γ) :=
  s.flatMap fun a => t.map (f a)

theorem cross_mem {s : List α} {t : List β} (f : α → β → γ)
    {a : α} {b : β} (h : a ∈ s) (g : b ∈ t) : f a b ∈ cross s t f :=
  List.mem_flatMap.mpr ⟨a,h,List.mem_map.mpr ⟨b,g,rfl⟩⟩

theorem cross_len (s : List α) (t : List β) (f : α → β → γ) :
    (cross s t f).length=s.length*t.length := by
  unfold cross
  induction s with
  | nil => simp
  | cons a s ih =>
    rw [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,Nat.succ_mul]
    omega

def catalog (m : Nat) : List (Instr (Label m)) :=
  let qs := Paths.labels m
  [.halt] ++ qs.map .incX ++ qs.map .incY ++ cross qs qs .decX ++ cross qs qs .decY

theorem label_mem (q : Label m) : q ∈ Paths.labels m := List.mem_ofFn.mpr ⟨q,rfl⟩

theorem complete (i : Instr (Label m)) : i ∈ catalog m := by
  have d (a b : Label m) (f : Label m → Label m → Instr (Label m)) :=
    cross_mem f (label_mem a) (label_mem b)
  cases i <;> simp [catalog,label_mem,d]

def choices (m : Nat) := 2*((m+1)*(m+1))+2*(m+1)+1

theorem count (m : Nat) : (catalog m).length=choices m := by
  simp only [catalog,List.length_append,List.length_cons,List.length_nil,
    List.length_map,cross_len,Paths.labels,List.length_ofFn,choices]
  omega

def belongs (q : Label m) : Atom m → Bool
  | .entry r _ | .terminal r => decide (q=r)
  | _ => false

def compatible (q : Label m) (i : Instr (Label m)) (a : Atom m) :=
  if belongs q a then tableOnly (fun _ => i) a else true

def possibleRows (u : List (Atom m)) :=
  (Paths.labels m).all fun q => (catalog m).any fun i => u.all (compatible q i)

private theorem at_row (p : Table m) (a : Atom m) :
    tableOnly p a=true ↔ ∀ q, compatible q (p q) a=true := by
  cases a with
  | entry q e =>
    simp only [tableOnly,compatible,belongs,decide_eq_true_eq]
    constructor
    · intro u r
      split
      next g => subst r;exact u
      rfl
    intro u
    simpa [Paths.lookup] using u q
  | terminal q =>
    simp [compatible,belongs,tableOnly]
    constructor
    · intro g r
      by_cases e : r=q
      · exact Or.inr (by rw [e,g])
      exact Or.inl e
    intro g
    exact (g q).resolve_left (by simp)
  | _ => simp [compatible,belongs,tableOnly]

theorem possibleRows_iff (u : List (Atom m)) :
    possibleRows u=true ↔ ∃ p : Table m, u.all (tableOnly p)=true := by
  rw [possibleRows,List.all_eq_true]
  constructor
  · intro h
    have valid (q : Label m) : ∃ i, u.all (compatible q i)=true := by
      obtain ⟨i,_,f⟩ := List.any_eq_true.mp (h q (label_mem q))
      exact ⟨i,f⟩
    let p : Table m := fun q => Classical.choose (valid q)
    refine ⟨p,List.all_eq_true.mpr ?_⟩
    intro a e
    exact (at_row p a).mpr fun q =>
      List.all_eq_true.mp (Classical.choose_spec (valid q)) a e
  rintro ⟨p,h⟩ q _
  refine List.any_eq_true.mpr ⟨p q,complete _,List.all_eq_true.mpr ?_⟩
  intro a e
  exact (at_row p a).mp (List.all_eq_true.mp h a e) q

def feasible (q : Label m) (w : Path m) :=
  let u := tests (beginAt q) w
  possibleRows u && possible true u && possible false u

theorem feasible_iff (q : Label m) (w : Path m) :
    feasible q w=true ↔ ∃ (p : Table m) (x y : Nat),
      (tests (beginAt q) w).all (Paths.read p x y)=true := by
  simp only [feasible,Bool.and_eq_true,possibleRows_iff,possible_iff,split_tests]
  constructor
  · rintro ⟨⟨⟨p,g⟩,⟨x,u⟩⟩,⟨y,v⟩⟩
    exact ⟨p,x,y,⟨g,u⟩,v⟩
  rintro ⟨p,x,y,⟨g,u⟩,v⟩
  exact ⟨⟨⟨p,g⟩,⟨x,u⟩⟩,⟨y,v⟩⟩

theorem keeps (p : Table m) (s : State m) (h : Nat) :
    feasible s.pc (Paths.history p s h)=true := by
  apply (feasible_iff _ _).mpr
  exact ⟨p,s.x,s.y,(start_trace p s _).mpr (by rw [Paths.history_length])⟩

end Rule30.Two.Reach.Pool
