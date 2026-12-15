import Rule30.SparseTagFrames
import Rule30.Plan.Horizon

/-!
A sharp pass count independently of ordinary command time. First
process the raw word, then at most one prefix to align the closed
records. Every whole pass thereafter halves all ranks or reports.
-/
namespace Rule30.SparseTag

open Rotor.Front.Pair.Compass.Bell.Aperture.Digits.Reflect
open CTS (horizon)

abbrev Near (c : State) (d : Nat) := Due c (horizon c d)

variable {c : State} {i j : Phase} {u v : Bits} {p : Prop} {d : Nat}

theorem nextPass (s : Sweep i u j v p) (w : Bits)
    (h : Near (atPhase j (w++v)) d) :
    Near (atPhase i (u++w)) (d+1) := by
  have e : u.length≤(atPhase i (u++w)).tape.length := by
    simp [atPhase]
  have k := CTS.offset _ d e
  have a := s.arrival w
  unfold At at a
  rw [a] at k
  exact enlarge (s.later w h) k

theorem beginning (s : Sweep i u j v p) (w : Bits) (h : p) :
    Near (atPhase i (u++w)) (d+1) := by
  apply enlarge (s.begins h w)
  have a := CTS.horizonMono (atPhase i (u++w)) (show 1≤d+1 by omega)
  rw [CTS.firstPass] at a
  exact Nat.le_trans (by simp [atPhase]) a


theorem wholePass (s : Sweep i u j v p) (h : Near (atPhase j v) d) :
    Near (atPhase i u) (d+1) := by
  have e := nextPass s [] h
  rwa [List.append_nil] at e

theorem bookPasses (xs : Records) (x : Bits) (h : x∈xs) (p : rank x≠0)
    (d : Nat) (b : (rank x).natAbs<2^d) :
    Near (atPhase 0 (stream (book xs))) d := by
  induction d generalizing xs x with
  | zero => rw [Nat.pow_zero] at b;omega
  | succ d ih =>
    rw [Nat.pow_succ] at b
    by_cases f : even xs
    · have u := f x h
      exact wholePass (complete xs f) (ih _ _ (List.mem_map_of_mem (f:=down) h)
        (by rw [division];omega) (by rw [division];omega))
    have e := duringRound xs f []
    rw [List.append_nil] at e
    apply enlarge e
    have a := CTS.horizonMono (atPhase 0 (stream (book xs))) (show 1≤d+1 by omega)
    rwa [CTS.firstPass] at a

theorem coveredBook (xs : Records) {m : Nat} (l : (book xs).length≤m) (a : Live 0 (book xs)) :
    Near (atPhase 0 (stream (book xs))) (m.log2+1) := by
  obtain ⟨x,h,t⟩ : ∃ x∈xs, rank x≠0 := by
    apply Classical.byContradiction
    intro q
    exact (signal xs).mp a (fun x i => Classical.byContradiction fun e => q ⟨x,i,e⟩)
  have v := Rule30.Rotor.Front.Pair.Compass.Bell.Aperture.Digits.Reflect.bound x
  have u : x.length+1≤(book xs).length := by
    obtain ⟨as,bs,rfl⟩ := List.append_of_mem h
    simp only [book,List.flatMap_append,List.flatMap_cons,closed,letters,List.length_append,
      List.length_cons,List.length_nil,List.length_map]
    omega
  exact bookPasses _ _ h t _ (Nat.lt_of_le_of_lt
    (by omega : (rank x).natAbs≤m) Nat.lt_log2_self)

theorem cutPasses (z : Int) (x y : Bits) (xs : Records) {m : Nat}
    (l : (closed x++(book xs++letters y)).length≤m)
    (a : Live (gate z) (closed x++(book xs++letters y))) :
    Near (atPhase (gate z) (stream (closed x++(book xs++letters y)))) (m.log2+2) := by
  rw [Live,stream_append] at a
  rw [stream_append]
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

    have u := coveredBook _ f b
    rw [←e,stream_append] at u
    exact nextPass (write x z g) _ u
  obtain ⟨_,s⟩ := closes z x g
  exact beginning s _ trivial

theorem latter (q : Phase) (ts : Line) {m : Nat} (l : ts.length≤m)
    (a : Live q ts) : Near (atPhase q (stream ts)) (m.log2+2) := by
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
        exact cutPasses _ _ _ _ l a
  have f := beginning (d:=m.log2+1) (check q ts) [] ((unaligned _ h _).mp a)
  rw [List.append_nil] at f
  exact f


theorem logarithmic (w : Bits) :
    Reaches (CTS.initial program w) ↔ Near (CTS.initial program w) (w.length.log2+3) := by
  constructor
  · intro h
    have p := pass 0 w
    rcases p.whole.mp h with a|a
    · have e := beginning (d:=w.length.log2+2) p [] a
      rw [List.append_nil] at e
      exact e
    exact wholePass p (latter _ _ (size 0 w).2.1 a)
  rintro ⟨k,_,h⟩
  exact ⟨k,h⟩

abbrev startAt (w : Bits) := CTS.initial program w

theorem boundary (w : Bits) (d : Nat) :
    At (startAt w) (horizon (startAt w) d)=target.source (stage w d) := by
  induction d with
  | zero => rw [stage,target.source_start];rfl
  | succ d ih =>
    rw [horizon,CTS.frontier,plus,stage,←(target.pass_spec _).1]
    unfold At at *
    rw [ih]


theorem away {w : Bits} {d : Nat} (p : prior w d) : ¬Near (startAt w) d := by
  induction d with
  | zero =>
    rintro ⟨i,g,_⟩
    rw [horizon] at g
    omega
  | succ d ih =>
    rintro ⟨i,g,m⟩
    by_cases h : i<horizon (startAt w) d
    · exact ih (fun j e => p j (by omega)) ⟨i,h,m⟩
    apply p d (Nat.lt_succ_self _)
    apply (target.pass_spec _).2.mpr
    rw [←boundary]
    rw [horizon,CTS.frontier] at g
    refine ⟨i-horizon (startAt w) d,by unfold At;omega,?_⟩
    rw [At,←CTS.later,Nat.add_sub_of_le (by omega)]
    exact m

theorem depthBound {w : Bits} {d : Nat} (p : prior w d) (h : Reaches (startAt w)) :
    d<w.length.log2+3 :=
  Nat.lt_of_not_ge fun e => away p (enlarge ((logarithmic w).mp h) (CTS.horizonMono _ e))

end Rule30.SparseTag
