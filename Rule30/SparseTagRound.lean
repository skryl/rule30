import Rule30.SparseTagAligned

/-!
A list of closed records can make any number of complete passes.
A pass which does not mark halves every signed rank at once.
-/
namespace Rule30.SparseTag

open Rotor.Front.Pair.Compass.Bell.Aperture.Digits.Reflect

abbrev Records := List Bits
def book (xs : Records) : Line := xs.flatMap closed
def even (xs : Records) := ∀ x∈xs, rank x%2=0
def zero (xs : Records) := ∀ x∈xs, rank x=0

theorem write (xs : Bits) (z : Int) (a : xs.foldl put z%2=0) :
    Pass (gate z) (closed xs) 0 (closed (retain z xs)) False := by
  have h := update z xs
  rw [show gate (xs.foldl put z)=7 by simp [gate,a]] at h
  exact app h copy

theorem rings (xs : Bits) (z : Int) (a : xs.foldl put z%2≠0) (ts : Line) :
    Live (gate z) (closed xs++ts) := by
  have h := update z xs
  rw [show gate (xs.foldl put z)=0 by simp [gate,a]] at h
  rw [Live,stream_append]
  exact ((join h alarm).reach _).mpr (.inl (.inr trivial))

theorem complete (xs : Records) (h : even xs) :
    Pass 0 (book xs) 0 (book (xs.map down)) False := by
  induction xs with
  | nil => exact idle _
  | cons x xs ih =>
    have a : rank x%2=0 := h _ (List.mem_cons_self ..)
    have b : even xs := fun _ m => h _ (List.mem_cons_of_mem _ m)
    exact app (write x (-1) a) (ih b)


theorem pass_or (xs : Records) (h : ¬even xs) (ts : Line) :
    Live 0 (book xs++ts) := by
  induction xs generalizing ts with
  | nil => exact (h (by simp [even])).elim
  | cons x xs ih =>
    rw [show book (x::xs)=closed x++book xs from rfl,List.append_assoc]
    by_cases g : rank x%2=0
    · have t : ¬even xs := by
        intro a
        apply h
        simpa only [even,List.forall_mem_cons] using And.intro g a
      rw [Live,stream_append]
      apply ((write x (-1) g).reach _).mpr
      right
      rw [←stream_append,List.append_assoc]
      exact ih t _
    exact rings x (-1) g _

theorem divided (x : Bits) (h : rank x%2=0) :
    rank (down x)=0 ↔ rank x=0 := by rw [division];omega

theorem descend (xs : Records) (h : zero xs) : zero (xs.map down) := by
  intro y l
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp l
  rw [division,h x hx]
  decide

theorem muted (xs : Records) (h : zero xs) : ¬Live 0 (book xs) := by
  rintro ⟨k,a⟩
  change Mark (At _ k) at a
  induction k using Nat.strongRecOn generalizing xs with
  | ind k ih =>
    cases xs with
    | nil => exact drained 0 ⟨k,a⟩
    | cons x xs =>
      have d := complete (x::xs) (fun y l => by rw [h y l];decide)
      have e : 0<(stream (book (x::xs))).length := by
        rw [lineSize]
        simp only [book,List.flatMap_cons,closed,List.length_append,List.length_cons,List.length_nil]
        omega

      have f := d.alarm []
      have b := d.next [] (k-(stream (book (x::xs))).length)
      simp only [List.nil_append,List.append_nil] at b f
      have g : (stream (book (x::xs))).length≤k :=
        Nat.le_of_not_gt (fun t => f.mpr ⟨k,t,a⟩)
      rw [Nat.add_sub_of_le g] at b
      rw [b] at a
      exact ih _ (by omega) _ (descend _ h) a

theorem persistent (xs : Records) (p : ¬Live 0 (book xs)) :
    even xs ∧ ¬Live 0 (book (xs.map down)) := by
  have e : even xs := by
    apply Classical.byContradiction
    intro h
    exact p (by simpa using pass_or xs h [])
  exact ⟨e,fun a => p ((complete xs e).whole.mpr (.inr a))⟩

theorem fixed (xs : Records) (p : ¬Live 0 (book xs)) (x : Bits) (a : x∈xs) :
    rank x=0 := by
  generalize e : (rank x).natAbs=k
  induction k using Nat.strongRecOn generalizing xs x with
  | ind k ih =>
    obtain ⟨evenly,q⟩ := persistent xs p
    by_cases z : k=0
    · omega
    have t := evenly x a
    apply (divided x (evenly x a)).mp
    exact ih _ (by rw [division];omega) _ q _ (List.mem_map_of_mem a) rfl

theorem signal (xs : Records) : Live 0 (book xs) ↔ ¬zero xs := by
  exact ⟨fun a b => muted _ b a, fun b => Classical.byContradiction fun h => b (fixed xs h)⟩

end Rule30.SparseTag
