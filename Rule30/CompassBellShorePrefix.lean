import Rule30.CompassBellShoreHistory

/-!
There is a computable answer to each *single* initial-cell query.
The bound on the command prefix grows with the requested address.
This does not give a computable finite patch. In fact any bound on
the support of this particular stream suffices to decide the mark.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Shore
open Plan (Target)
open Pulse (Word)
open CTS (next initial)

def depth (i : Int) := i.toNat.log2/6+1

def prior (p : Target) (z : Nat) (w : Word) (n : Nat) :=
  (List.range n).all fun m => !(decide (13 ∣ (command p z w m).stamp))

def prefixRows (p : Target) (z : Nat) (w : Word) (bound : Nat) :=
  ((List.range bound).filter (prior p z w)).map (command p z w)

def cell (p : Target) (z : Nat) (w : Word) (i : Int) :=
  install (prefixRows p z w (depth i)) i

variable (p : Target) (z : Nat) (w : Word)

theorem depth_enough (n : Nat) : n<depth (command p z w n).pin := by
  have h := record_bound p z w n
  have a : 2^(6*n)≤(command p z w n).stamp :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos (Port.body p z n (state p w n).tape))
  have b : 2^(6*n)≤(command p z w n).pin.toNat := by
    unfold Entry.pin port age
    omega
  have d := (Nat.le_log2 (by omega : (command p z w n).pin.toNat≠0)).mpr b
  unfold depth
  omega

theorem before_iff (n : Nat) :
    prior p z w n=true ↔ ∀ m<n, ¬(command p z w m).hot := by
  simp only [prior,List.all_eq_true,List.mem_range,Bool.not_eq_true',decide_eq_false_iff_not,
    Entry.active]

theorem listed (n : Nat) {a : Entry} :
    a∈prefixRows p z w n ↔ ∃ i<n, a=command p z w i ∧ ∀ m<i, ¬(command p z w m).hot := by
  simp only [prefixRows,List.mem_map,List.mem_filter,List.mem_range,before_iff]
  constructor
  · rintro ⟨i,⟨lo,e⟩,rfl⟩
    exact ⟨i,lo,rfl,e⟩
  rintro ⟨i,lo,rfl,e⟩
  exact ⟨i,⟨lo,e⟩,rfl⟩

theorem answers : Loaded (cell p z w) (history p z w) := by
  constructor
  · intro a h
    obtain ⟨n,rfl,c⟩ := h
    exact (installed _).1 _ ((listed p z w _).mpr ⟨n,depth_enough p z w n,rfl,c⟩)
  intro i e
  obtain ⟨b,m,a⟩ := (installed (prefixRows p z w (depth i))).2 i e
  obtain ⟨n,_,rfl,c⟩ := (listed p z w _).mp m
  exact ⟨_,⟨n,rfl,c⟩,a⟩

theorem supplied :
    (∃ t, Heard (cell p z w) t) ↔ Halts next p.marked (initial p.prog w) :=
  (answers p z w).correct.trans (history_iff p z w)

theorem only_one {i j : Int} (a : cell p z w i≠wall i) (b : cell p z w j≠wall j) :
    i=j := by
  obtain ⟨u,r,v,rfl⟩ := ((answers p z w).change _).mp a
  obtain ⟨u',r',v',rfl⟩ := ((answers p z w).change _).mp b
  rw [unique p z w r r' v v']

theorem no_change : cell p z w=wall ↔ ¬Halts next p.marked (initial p.prog w) := by
  constructor
  · intro e h
    obtain ⟨t,a⟩ := (supplied p z w).mpr h
    rw [e] at a
    exact absent _ a
  exact fun h => (answers p z w).still (fun e => h ((history_iff p z w).mp e))

/-- A bound on where the changed cell could be gives a finite
decision procedure for the source. No such bound is constructed. -/
theorem support_cost {B : Nat} (support : ∀ i≥(B:Int), cell p z w i=wall i) :
    Halts next p.marked (initial p.prog w) ↔ ∃ n<B, p.marked (state p w n) := by
  constructor
  · intro h
    obtain ⟨a,r,u⟩ := (history_iff p z w).mpr h
    have d := ((answers p z w).change a.pin).mpr ⟨a,r,u,rfl⟩
    have lo : ¬(B:Int)≤a.pin := fun e => d (support _ e)
    obtain ⟨n,rfl,_⟩ := r
    have v := record_bound p z w n
    exact ⟨n,by omega,(mark p z w n).mp u⟩
  rintro ⟨n,_,v⟩
  exact ⟨n,v⟩

end Rule30.Rotor.Front.Pair.Compass.Bell.Shore
