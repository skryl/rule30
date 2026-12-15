import Rule30.SparseTagClosure

/-!
Split at the terminators. If there are no terminators then neither
of the two aligned phases can ever make one. Otherwise test the
closed intermediate records and the joint at the tape boundary.
-/
namespace Rule30.SparseTag

open Rotor.Front.Pair.Compass.Bell.Aperture.Digits.Reflect

def pieces : Line → Records × Bits
  | [] => ([],[])
  | none::ts =>
    let (xs,y) := pieces ts
    ([]::xs,y)
  | some b::ts =>
    match pieces ts with
    | ([],y) => ([],b::y)
    | (x::xs,y) => ((b::x)::xs,y)

theorem regroup (ts : Line) : book (pieces ts).1++letters (pieces ts).2=ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    cases h : pieces ts with
    | mk xs y =>
      rw [h] at ih
      cases t with
      | none =>
        rw [pieces,h]
        exact congrArg (none :: ·) ih
      | some b =>
        cases xs <;> rw [pieces,h] <;> exact congrArg (some b :: ·) ih

theorem openEnd (z : Int) (xs : Bits) : ¬Live (gate z) (letters xs) := by
  rintro ⟨k,a⟩
  change Mark (At _ k) at a
  induction k using Nat.strongRecOn generalizing z xs with
  | ind k ih =>
    cases xs with
    | nil => exact drained _ ⟨k,a⟩
    | cons x xs =>
      have d := update z (x::xs)
      have e : 0<(stream (letters (x::xs))).length := by
        rw [lineSize];simp [letters]
      have f := d.alarm []
      have b := d.next [] (k-(stream (letters (x::xs))).length)
      simp only [List.nil_append,List.append_nil] at b f

      have g : (stream (letters (x::xs))).length≤k :=
        Nat.le_of_not_gt (fun t => f.mpr ⟨k,t,a⟩)
      rw [Nat.add_sub_of_le g] at b
      rw [b] at a
      exact ih _ (by omega) _ _ a

def quiet (z : Int) : Records × Bits → Prop
  | ([],_) => True
  | (x::xs,y) => zero xs ∧ joint z x y=0

theorem decideLine (z : Int) (ts : Line) :
    Live (gate z) ts ↔ ¬quiet z (pieces ts) := by
  have r := regroup ts
  cases h : pieces ts with
  | mk xs y =>
    rw [h] at r
    rw [←r]
    cases xs with
    | nil => exact iff_of_false (openEnd z y) (by simp [quiet])
    | cons x xs =>
      change Live (gate z) ((closed x++book xs)++letters y) ↔ _
      rw [List.append_assoc]
      exact around z x y xs

end Rule30.SparseTag
