import Rule30.DoubleLiveRoutePathsCheck

/-!
The complete, duplicate-free list of motion and label guesses.
Its shape is independent of all initial values and table entries.
The actual history can be used in a proof of uniqueness without
finding it during encoding.
-/
namespace Rule30.Two.Paths
open Ray (Label Table State)

private def grid {α β : Type} (s : List α) (t : List β) :=
  s.flatMap (fun a => t.map (fun b => (a,b)))

private theorem mem_grid {α β : Type} {s : List α} {t : List β} {a : α} {b : β} :
    (a,b) ∈ grid s t ↔ a ∈ s ∧ b ∈ t := by simp [grid]

private theorem size_grid {α β : Type} (s : List α) (t : List β) :
    (grid s t).length=s.length*t.length := by
  induction s with
  | nil => simp [grid]
  | cons a s ih =>
    unfold grid at *
    rw [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,Nat.succ_mul]
    omega

private theorem distinct_grid {α β : Type} {s : List α} {t : List β}
    (a : s.Nodup) (b : t.Nodup) : (grid s t).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro u _
    exact List.Pairwise.map _ (fun i j h e => h (congrArg Prod.snd e)) b
  apply List.Pairwise.imp _ a
  intro u v h i e j f r
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp e
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp f
  exact h (congrArg Prod.fst r)

def moves : List Move := [.incX,.incY,.decX,.zeroX,.decY,.zeroY,.wait]
def labels (m : Nat) := List.ofFn (fun i : Label m => i)
def edges (m : Nat) := grid moves (labels m)
def paths (m : Nat) : Nat → List (Path m)
  | 0 => [[]]
  | k+1 => (grid (edges m) (paths m k)).map (fun z => z.1::z.2)

variable {m h x y : Nat} {r : Place m} {s : State m} {w : Path m}

theorem distinct (m h : Nat) : (paths m h).Nodup := by
  have g : (labels m).Nodup := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj l
    simp only [labels,List.getElem_ofFn]
    intro e
    exact Nat.ne_of_lt l (congrArg Fin.val e)
  have e : (edges m).Nodup := distinct_grid (by decide : moves.Nodup) g
  induction h with
  | zero => simp [paths]
  | succ h ih =>
    rw [paths]
    apply List.Pairwise.map _ _ (distinct_grid e ih)
    rintro ⟨u,v⟩ ⟨u',v'⟩ a b
    apply a
    simpa only [List.cons.injEq,Prod.mk.injEq] using b

theorem count (m h : Nat) : (paths m h).length=(7*(m+1))^h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [paths,List.length_map,size_grid,edges,size_grid,labels,List.length_ofFn,
      show moves.length=7 by rfl,ih,Nat.pow_succ,Nat.mul_comm]

theorem member (h : Nat) (w : Path m) : w ∈ paths m h ↔ w.length=h := by
  induction h generalizing w with
  | zero => simp [paths]
  | succ h ih =>
    rw [paths,List.mem_map]
    cases w with
    | nil => simp
    | cons e w =>
      have all : e ∈ edges m := by
        rcases e with ⟨d,q⟩
        rw [edges,mem_grid]
        exact ⟨by cases d <;> decide,List.mem_ofFn.mpr ⟨q,rfl⟩⟩
      constructor
      · rintro ⟨⟨u,v⟩,f,b⟩
        obtain ⟨rfl,rfl⟩ := List.cons.inj b
        exact congrArg Nat.succ ((ih v).mp (mem_grid.mp f).2)
      intro b
      exact ⟨⟨e,w⟩,mem_grid.mpr ⟨all,(ih w).mpr (by simpa using b)⟩,rfl⟩

def beginAt (q : Label m) : Place m := ⟨q,0,0⟩

def valid (p : Table m) (s : State m) := check p s.x s.y (beginAt s.pc)

theorem accepts (p : Table m) (s : State m) (e : w ∈ paths m h) :
    valid p s w=true ↔ w=history p s h ∧ stopped p (iterateSource (step p) s h) := by
  have g : Realizes (beginAt s.pc) s s.x s.y := by simp [Realizes,beginAt]
  rw [valid,g.check,(member _ _).mp e]

theorem unique (p : Table m) (s : State m) (e : w ∈ paths m h) {z : Path m}
    (f : z ∈ paths m h) (a : valid p s w=true) (b : valid p s z=true) : w=z :=
  ((accepts p s e).mp a).1.trans ((accepts p s f).mp b).1.symm

theorem exists_path (p : Table m) (s : State m) (h : Nat) :
    (paths m h).any (valid p s)=true ↔ stopped p (iterateSource (step p) s h) := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨w,e,f⟩
    exact ((accepts p s e).mp f).2
  intro f
  have e := (member h (history p s h)).mpr (history_length _ _ _)
  exact ⟨_,e,(accepts p s e).mpr ⟨rfl,f⟩⟩

theorem by_horizon (p : Table m) (s : State m) (h : Nat) :
    stopped p (iterateSource (step p) s h) ↔
      ∃ t, t≤h ∧ stopped p (iterateSource (step p) s t) := by
  constructor
  · exact fun e => ⟨_,Nat.le_refl _,e⟩
  rintro ⟨t,l,e⟩
  have add (f : State m → State m) (s : State m) (i j : Nat) :
      iterateSource f s (i+j)=iterateSource f (iterateSource f s i) j := by
    induction i generalizing s with
    | zero => rw [Nat.zero_add];rfl
    | succ i ih => rw [Nat.succ_add,iterateSource,ih];rfl
  rw [← Nat.add_sub_of_le l,add,Two.fixed e]
  exact e

end Rule30.Two.Paths
