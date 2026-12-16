import Rule30.DoubleRelayBobbinTrackCode

/-! The program word has quadratic size in the alphabet bound and
linear size in the maximum output length. The bound is independent
of the controller's initial word and trajectory. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Alphabet
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

variable {α : Type} (a : Alphabet α) (c : Controller α)

theorem B_bound : a.B≤4*(3*a.n+2) := by
  have v := Nat.log2_self_le (n:=3*a.n+2) (by omega)
  rw [B,h,Nat.pow_succ,Nat.pow_succ]
  omega

theorem capacity_min : 2+32*a.B≤a.capacity c := by
  have h := (a.mem_slots c .even .junk).mpr rfl
  have v : a.demand c (.even,.junk)≤a.capacity c :=
    fold_high (List.mem_map.mpr ⟨(.even,.junk),h,rfl⟩)
  change (a.left c .even .junk).length+(a.right c .even .junk).length≤_ at v
  simp only [left,right,tape,parts,List.flatMap_singleton,block_length,width,
    List.length_cons,List.length_nil] at v
  omega

theorem capacity_pos : 1≤a.capacity c := by have := a.capacity_min c;omega

theorem size_pos : 0<a.size c := by
  exact Nat.mul_pos (Nat.mul_pos (by decide) (Nat.lt_of_lt_of_le (by decide) a.base))
    (a.capacity_pos c)

theorem tape_length_le (P : Word) (v : List (Sym α)) :
    (a.tape c P v).length≤v.length*(P.length+20*a.B) := by
  induction v with
  | nil => simp [tape]
  | cons s v ih =>
    rw [tape,List.flatMap_cons,List.length_append,block_length,List.length_cons,
      Nat.succ_mul,Nat.add_comm (_*_)]
    exact Nat.add_le_add (Nat.add_le_add_left (width_hi c a.B s) _) ih

variable {r : Nat}

private theorem count_parts (e : ∀b x,(c.output b x).length≤r) (l : Lane) (s : Sym α) :
    (parts c l s).2.length≤max 1 r := by
  cases s with
  | cell lead x =>
    have v := e (signal c l x) x
    rw [parts]
    cases u : c.output (signal c l x) x with
    | nil => exact Nat.le_max_left 1 r
    | cons y ys =>
      rw [u,List.length_cons] at v
      simpa only [mark,List.length_cons,List.length_map] using Nat.le_trans v (Nat.le_max_right 1 r)
  | _ => exact Nat.le_max_left 1 r

theorem demand_bound (e : ∀b x,(c.output b x).length≤r) (p : Lane × Sym α) :
    a.demand c p≤(max 1 r+1)*(1+20*a.B) := by
  rw [demand,left,right,block_length,Nat.succ_mul,Nat.add_comm (_*_)]
  exact Nat.add_le_add (Nat.add_le_add_left (width_hi c a.B _) _)
    (Nat.le_trans (a.tape_length_le c _ _) (Nat.mul_le_mul_right _ (count_parts c e _ _)))

private theorem fold_limit {l : List Nat} {k b : Nat} (z : b≤k) (g : ∀v∈l,v≤k) :
    l.foldr max b≤k := by
  induction l with
  | nil => exact z
  | cons x xs ih =>
    rw [List.foldr_cons,Nat.max_le]
    exact ⟨g _ (.head _),ih (fun v h => g v (.tail _ h))⟩

theorem capacity_tight (e : ∀b x,(c.output b x).length≤r) :
    a.capacity c≤(max 1 r+1)*(1+20*a.B) := by
  apply fold_limit
  · exact Nat.mul_pos (Nat.succ_pos _) (by omega)
  intro v h
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp h
  exact a.demand_bound c e p

theorem capacity_bound (e : ∀b x,(c.output b x).length≤r) :
    a.capacity c≤(r+2)*(1+20*a.B) :=
  Nat.le_trans (a.capacity_tight c e) (Nat.mul_le_mul_right _ (by omega))

theorem cost (e : ∀b x,(c.output b x).length≤r) :
    a.size c≤64*(3*a.n+2)*((r+2)*(1+80*(3*a.n+2))) := by
  have p := a.B_bound
  exact Nat.mul_le_mul (by omega : 16*a.B≤64*(3*a.n+2))
    (Nat.le_trans (a.capacity_bound c e) (Nat.mul_le_mul_left _ (by omega)))

def maxOutput :=
  (a.all.map (fun x => max (c.output false x).length (c.output true x).length)).foldr max 0

theorem maxOutput_le : a.maxOutput c≤r ↔ ∀b x,(c.output b x).length≤r := by
  constructor
  · have aux {v : Nat} {xs : List Nat} (h : v∈xs) : v≤xs.foldr max 0 := by
      induction xs with
      | nil => contradiction
      | cons x xs ih =>
        rw [List.foldr_cons]
        rcases List.mem_cons.mp h with rfl|h
        · exact Nat.le_max_left _ _
        exact Nat.le_trans (ih h) (Nat.le_max_right _ _)
    intro l b x
    have d : max (c.output false x).length (c.output true x).length≤a.maxOutput c :=
      aux (List.mem_map.mpr ⟨x,a.complete x,rfl⟩)
    have u := Nat.max_le.mp (Nat.le_trans d l)
    cases b
    · exact u.1
    exact u.2
  intro e
  apply fold_limit (Nat.zero_le _)
  intro v h
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
  exact Nat.max_le.mpr ⟨e false x,e true x⟩

theorem program_bound :
    (a.program c).length≤64*(3*a.n+2)*((a.maxOutput c+2)*(1+80*(3*a.n+2))) := by
  rw [program_length]
  exact a.cost c ((a.maxOutput_le c).mp (Nat.le_refl _))

end Rule30.DoubleRelay.Bobbin.Track.Alphabet
