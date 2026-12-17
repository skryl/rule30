import Rule30.TrackQuorumSubset

/-! An online register uses only the latest raw bit, the tick and
a candidate key. The choice is unbounded in general but always fits
a cube of logarithmic side. Searching this cube and replaying the
chosen reference stream are external computations. -/
namespace Rule30.TrackQuorum.Subset
open DFA (Agree)
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

def test (t : Nat) (a : State) (b : Bool) (k : Key) :=
  (signal k t == b) && (List.range t).all (fun i => signal k i == read a i)

def update (t : Nat) (a : State) (b : Bool) : State :=
  if read a t=b then a else (search (radius (t+1))).find? (test t a b)

def register (f : Stream) : Nat → State
  | 0 => none
  | t+1 => update t (register f t) (f t)

variable {t n : Nat} {a : State} {f : Stream} {k : Key}

theorem verify (t : Nat) (a : State) (b : Bool) (k : Key) :
    test t a b k=true ↔ signal k t=b ∧ Agree t (signal k) (read a) := by
  simp [test,Agree]

theorem growth {i j : Nat} (h : fits i a) (l : i≤j) : fits j a := by
  cases a with
  | none => trivial
  | some b => exact Nat.le_trans h l

theorem space (f : Stream) (t : Nat) : fits (radius t) (register f t) := by
  induction t with
  | zero => trivial
  | succ t ih =>
    rw [register,update]
    split
    · exact growth ih (grows (by omega))
    cases e : (search (radius (t+1))).find? (test t (register f t) (f t)) with
    | none => trivial
    | some k => exact (available _ _).mp (List.mem_of_find?_eq_some e)

structure Valid (k : Key) (t : Nat) (a : State) : Prop where
  prior : Agree t (read a) (signal k)
  small : fits (size k) a
  known : a≠none → size k≤radius t

theorem advance (p : Two.CM.Table) (x y : Nat)
    (h : Valid (key p x y) t a) :
    Valid (key p x y) (t+1) (update t a (signal (key p x y) t)) := by
  let k := key p x y
  rw [update]
  split
  · rename_i same
    refine ⟨fun i l => ?_,h.small,fun g => Nat.le_trans (h.known g) (grows (by omega))⟩
    by_cases e : i=t
    · subst i;exact same
    exact h.prior i (by omega)
  rename_i diff
  have l : size k≤radius (t+1) := by
    by_cases e : a=none
    · subst a
      exact threshold p x y t (Ne.symm diff)
    exact Nat.le_trans (h.known e) (grows (by omega))
  have yes : test t a (signal k t) k=true :=
    (verify ..).mpr ⟨rfl,fun i d => (h.prior i d).symm⟩
  obtain ⟨b,e,u,v⟩ := lookup yes l
  change Valid k _ ((search _).find? (test t a (signal k t)))
  rw [e]
  obtain ⟨r,q⟩ := (verify ..).mp u
  refine ⟨fun i d => ?_,v,fun _ => l⟩
  by_cases z : i=t
  · subst i;exact r
  exact (q i (by omega)).trans (h.prior i (by omega))

theorem invariant (p : Two.CM.Table) (x y t : Nat) :
    let k := key p x y
    Valid k t (register (signal k) t) := by
  dsimp only
  induction t with
  | zero => exact ⟨fun i g => False.elim (by omega),trivial,fun e => False.elim (e rfl)⟩
  | succ t ih => exact advance p x y ih

theorem limited (p : Two.CM.Table) (x y t : Nat) :
    let k := key p x y
    register (signal k) t ∈ pool (min (size k) (radius t)) := by
  dsimp only
  rw [contains]
  have a := (invariant p x y t).small
  have b := space (signal (key p x y)) t
  cases g : register (signal (key p x y)) t with
  | none => trivial
  | some u =>
    rw [g] at a b
    exact Nat.le_min.mpr ⟨a,b⟩

theorem histories (t : Nat) :
    ∃book : List Stream, book.length=radius t ^ 3 + 1 ∧
      ∀p x y,∃g∈book,Agree t g (DFA.column (Half.board p x y)) := by
  refine ⟨(pool (radius t)).map read,by rw [List.length_map,count],fun p x y => ?_⟩
  rw [←expand]
  exact ⟨_,List.mem_map.mpr ⟨_,(contains ..).mpr (space _ t),rfl⟩,(invariant p x y t).prior⟩

end Rule30.TrackQuorum.Subset
