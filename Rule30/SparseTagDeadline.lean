import Rule30.SparseTagLimit

/-!
The first marked command, if any, is bounded for every original tape.
A partial record may need the suffix of the list to close its next
copy. Charge this initial transfer once before applying the rank bound.
-/
namespace Rule30.SparseTag

open Rule30.Rotor.Front.Pair.Compass.Bell.Aperture.Digits.Reflect

def extra (m : Nat) := 7*m+(m.log2+1)*(7*m)
def deadline (m : Nat) := m+extra m

theorem fromCut (z : Int) (x y : Bits) (xs : Records) {m : Nat}
    (l : (closed x++(book xs++letters y)).length≤m)
    (a : Live (gate z) (closed x++(book xs++letters y))) :
    Due (atPhase (gate z) (stream (closed x++(book xs++letters y)))) (extra m) := by
  rw [Live,stream_append] at a
  rw [stream_append]
  have v : (stream (closed x)).length≤7*m := by
    rw [lineSize]
    rw [List.length_append] at l
    omega
  by_cases g : x.foldl put z%2=0
  · have b := ((write x z g).reach (stream (book xs++letters y))).mp a
    rw [false_or,←stream_append] at b
    have e : (book xs++letters y)++closed (retain z x) =
        book (xs++[y++retain z x]) := by
      simp only [book,List.flatMap_append,closed,letters,List.map_append,List.flatMap_cons,
        List.flatMap_nil,List.append_nil,List.append_assoc]
    rw [e] at b
    have f : (book (xs++[y++retain z x])).length≤m := by
      rw [←e]
      have t := shrinking x z
      simp only [closed,letters,List.length_append,List.length_cons,List.length_nil,
        List.length_map] at *
      omega

    have u := withinBook _ f b
    rw [←e,stream_append] at u
    exact enlarge ((write x z g).later _ u) (by unfold extra;omega)
  obtain ⟨_,s⟩ := closes z x g
  exact enlarge (s.begins trivial _) (by unfold extra;omega)

theorem remaining (q : Phase) (ts : Line) {m : Nat} (l : ts.length≤m)
    (a : Live q ts) : Due (atPhase q (stream ts)) (extra m) := by
  by_cases h : q.val%7=0
  · obtain ⟨z,rfl⟩ : ∃ z, q=gate z := by
      rcases (by omega : q.val=0 ∨ q.val=7) with g|g
      · exact ⟨1,Fin.ext g⟩
      exact ⟨0,Fin.ext g⟩
    have r := regroup ts
    cases d : pieces ts with
    | mk xs y =>
      rw [d] at r
      rw [←r] at a l ⊢
      cases xs with
      | nil => exact (openEnd z y a).elim
      | cons x xs =>
        rw [show book (x::xs)=closed x++book xs from rfl,List.append_assoc] at a l ⊢
        exact fromCut _ _ _ _ l a
  have f := (check q ts).begins ((unaligned _ h _).mp a) []
  rw [List.append_nil] at f
  exact enlarge f (by rw [lineSize];unfold extra;omega)

theorem due (w : Bits) :
    Reaches (CTS.initial program w) ↔
      Due (CTS.initial program w) (deadline w.length) := by
  constructor
  · intro h
    have p := pass 0 w
    rcases p.whole.mp h with a|a
    · have b := p.begins a []
      rw [List.append_nil] at b
      exact enlarge b (Nat.le_add_right ..)
    have t := remaining _ _ (size 0 w).2.1 a
    have b := p.later [] (by simpa only [List.nil_append] using t)
    rw [List.append_nil] at b
    exact b
  rintro ⟨k,_,e⟩
  exact ⟨k,e⟩

end Rule30.SparseTag
