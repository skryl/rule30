import Rule30.SparseTagRound

/-!
Closing the cut through an E-delimited word. No input alignment
assumption is made at the first record boundary. The deciding
equation can be built from the original tokens without computing
which of them are copied on a later pass.
-/
namespace Rule30.SparseTag

open Rotor.Front.Pair.Compass.Bell.Aperture.Digits.Reflect

def orient (xs : Bits) (v : Int) : Int :=
  match xs with
  | [] => v
  | b::bs => orient bs (if b then v else -v)

theorem affine (xs : Bits) (u v : Int) :
    xs.foldl put u=xs.foldl put v+orient xs (u-v) := by
  induction xs generalizing u v with
  | nil => simp [orient];omega
  | cons b bs ih =>
    rw [List.foldl_cons,List.foldl_cons,ih (put u b) (put v b),orient]
    cases b <;> simp [put] <;> congr 1 <;> omega

theorem twice (xs : Bits) (v : Int) : orient xs (2*v)=2*orient xs v := by
  induction xs generalizing v with
  | nil => rfl
  | cons b bs ih =>
    rw [orient,orient,←ih]
    cases b <;> simp <;> congr 1 <;> omega

theorem orient_append (xs ys : Bits) (v : Int) :
    orient (xs++ys) v=orient ys (orient xs v) := by
  induction xs generalizing v with
  | nil => rfl
  | cons b bs ih => rw [List.cons_append,orient,orient,ih]

theorem unchanged (xs : Bits) (z v : Int) : orient (retain z xs) v=orient xs v := by
  induction xs generalizing z v with
  | nil => rfl
  | cons b bs ih =>
    rw [retain,orient_append,ih]
    cases b <;> by_cases e : z%2=0 <;> simp [emit,e,orient]


def joint (z : Int) (x y : Bits) :=
  x.foldl put z+orient x (2*(rank y-z/2))

theorem seam (z : Int) (x y : Bits) :
    joint z x y=0 ↔ x.foldl put z%2=0 ∧ rank (y++retain z x)=0 := by
  rw [joint,twice,rank,rank,List.foldl_append,affine (retain z x) _ (z/2),shift,unchanged]
  change x.foldl put z+2*orient x (rank y-z/2)=0 ↔
    _ ∧ x.foldl put z/2+orient x (rank y-z/2)=0
  omega

theorem book_append (xs ys : Records) : book (xs++ys)=book xs++book ys :=
  List.flatMap_append

theorem around (z : Int) (x y : Bits) (xs : Records) :
    Live (gate z) (closed x++(book xs++letters y)) ↔
      ¬(zero xs ∧ joint z x y=0) := by
  rw [seam]
  by_cases g : x.foldl put z%2=0
  · have u := (write x z g).reach (stream (book xs++letters y))
    have e : (book xs++letters y)++closed (retain z x) =
        book (xs++[y++retain z x]) := by
      simp only [book,List.flatMap_append,closed,letters,List.map_append,List.flatMap_cons,
        List.flatMap_nil,List.append_nil,List.append_assoc]
    rw [←stream_append,←stream_append,e,false_or] at u
    rw [Live,u,show Reaches _=Live 0 (book (xs++[y++retain z x])) from rfl,signal]
    simp only [zero,List.forall_mem_append,List.forall_mem_singleton,g,true_and]
  exact iff_of_true (rings _ _ g _) (by simp [g])

end Rule30.SparseTag
