import Rule30.BobbinLogicTailPrimeEpochSwitchMarkerReturn

/-! Reuse the same five-cell packet for any finite sequence of literal
operand pairs. The layout size is a function only of the pair count. -/

namespace Rule30.WriteChain.Marker

abbrev Op := Bool × Bool

def width : Nat → Nat
  | 0 => 4
  | n+1 => 2 * delay (width n) + width n

theorem room (n : Nat) : 4 ≤ width n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => rw [width];omega

/-- The suffix is always prepared with the dummy bit false. The
preceding station only copies sites at offset four or higher from it. -/
def prepare (c : Bool) : List Op → Tape
  | [] => corridor c
  | (x,y)::xs => station (delay (width xs.length)) c x y (prepare false xs)

def Ready (w : Tape) (c : Bool) (xs : List Op) : Prop :=
  ∀ j, j < width xs.length → w j = prepare c xs j

def cost : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, m => delay (width (n+m)) + cost n m

theorem size (n m : Nat) :
    2 * cost n m + width m = width (n+m) := by
  induction n with
  | zero => rw [cost,Nat.zero_add m];omega
  | succ n ih => rw [cost,Nat.succ_add,width];omega

theorem independentTail (u v : Bool) (xs : List Op) (j : Nat) (h : 0 < j) :
    prepare u xs j = prepare v xs j := by
  have hc : corridor u j = corridor v j := by
    match j with
    | 0 => omega
    | 1 | 2 | 3 | _+4 => rfl
  match xs with
  | [] => exact hc
  | (x,y)::xs => rw [prepare,prepare,station,station,hc]

theorem start (c : Bool) (xs : List Op) : Marked (prepare c xs) c := by
  match xs with
  | [] => exact ⟨rfl,rfl,rfl,rfl⟩
  | (x,y)::xs => exact (literals _ (delayMin _) _ _ _ _).1

theorem replace (c : Bool) (xs : List Op) :
    put c (prepare false xs) = prepare c xs := by
  funext j
  rw [put]
  split
  · have h := start c xs
    match j with
    | 0 => exact h.1.symm
    | 1 => exact h.2.1.symm
    | 2 => exact h.2.2.1.symm
    | 3 => exact h.2.2.2.symm
    | _+4 => omega
  · exact independentTail _ _ _ _ (by omega)

variable {w : Tape} {c x y : Bool} {xs ys : List Op}

theorem Ready.mark (h : Ready w c xs) : Marked w c :=
  markedOf (start c xs) (fun j hj => h j (Nat.lt_of_lt_of_le hj (room _)))

theorem Ready.move (h : Ready w c ((x,y)::xs)) :
    Ready (evolve w (delay (width xs.length))) (gate c x y) xs := by
  intro j hj
  have e := cone h (delay (width xs.length)) j (by rw [List.length_cons,width];omega)
  rw [e,prepare,one _ _ _ _ _ _ hj,replace]

def compute (c : Bool) (xs : List Op) : Bool :=
  xs.foldl (fun b a => gate b a.1 a.2) c

theorem Ready.consume (h : Ready w c (xs++ys)) :
    Ready (evolve w (cost xs.length ys.length)) (compute c xs) ys := by
  induction xs generalizing w c with
  | nil => exact h
  | cons a xs ih =>
    obtain ⟨x,y⟩ := a
    rw [List.cons_append] at h
    have q := ih h.move
    rw [List.length_append] at q
    rw [List.length_cons,cost,plus]
    exact q

/-- Suffix sites other than the four control cells were already present,
literally and in the same order, at installation. -/
theorem layout (c : Bool) (xs ys : List Op) (j : Nat) (hj : 4 ≤ j) :
    prepare c (xs++ys) (2*cost xs.length ys.length+j) = prepare false ys j := by
  induction xs generalizing c with
  | nil =>
    rw [List.nil_append,List.length_nil,cost,Nat.mul_zero,Nat.zero_add]
    exact independentTail _ _ _ _ (by omega)
  | cons a xs ih =>
    obtain ⟨x,y⟩ := a
    rw [List.cons_append,prepare,List.length_append,List.length_cons,cost,station,
      if_neg (by omega),if_neg (by omega)]
    rw [show 2*(delay (width (xs.length+ys.length))+cost xs.length ys.length)+j-
          2*delay (width (xs.length+ys.length))=2*cost xs.length ys.length+j by omega]
    exact ih false

theorem Ready.unread (h : Ready w c (xs++ys)) (j : Nat) (lo : 4≤j)
    (hi : j < width ys.length) :
    evolve w (cost xs.length ys.length) j = w (2*cost xs.length ys.length+j) := by
  rw [h.consume j hi,h _ (by rw [List.length_append,←size];omega),layout _ _ _ _ lo]
  exact independentTail _ _ _ _ (by omega)

end Rule30.WriteChain.Marker
