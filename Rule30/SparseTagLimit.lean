import Rule30.SparseTagLanguage

/-!
A bound in ordinary source commands, including the first scan.
Every complete pass without a mark divides all closed ranks by two.
No silent generation can increase the length of a closed record.
-/
namespace Rule30.SparseTag

open Rule30.Rotor.Front.Pair.Compass.Bell.Aperture.Digits.Reflect

abbrev Due (c : State) (n : Nat) := target.during c n

theorem enlarge {c : State} {m n : Nat} (h : Due c m) (a : m≤n) : Due c n := by
  obtain ⟨k,l,t⟩ := h
  exact ⟨k,by omega,t⟩

variable {i j : Phase} {u v : Bits} {p : Prop}

theorem Sweep.begins (s : Sweep i u j v p) (h : p) (w : Bits) :
    Due (atPhase i (u++w)) u.length := (s.alarm w).mp h

theorem Sweep.later (s : Sweep i u j v p) (w : Bits) {n : Nat}
    (h : Due (atPhase j (w++v)) n) : Due (atPhase i (u++w)) (u.length+n) := by
  obtain ⟨k,l,t⟩ := h
  refine ⟨u.length+k,by omega,?_⟩
  change Mark (At _ _)
  rw [s.next]
  exact t

theorem closes (z : Int) (x : Bits) (a : x.foldl put z%2≠0) :
    ∃ l, Pass (gate z) (closed x) 7 l True := by
  have e := update z x
  rw [show gate (x.foldl put z)=0 by simp [gate,a]] at e
  exact ⟨_,(join e alarm).iff (by simp)⟩

theorem duringRound (xs : Records) (h : ¬even xs) (w : Bits) :
    Due (atPhase 0 (stream (book xs)++w)) (stream (book xs)).length := by
  induction xs generalizing w with
  | nil => exact (h (by simp [even])).elim
  | cons x xs ih =>
    rw [show book (x::xs)=closed x++book xs from rfl, stream_append,List.length_append,
      List.append_assoc]
    by_cases g : rank x%2=0
    · have t : ¬even xs := by
        intro a
        apply h
        simpa only [even,List.forall_mem_cons] using And.intro g a
      apply (write x (-1) g).later
      rw [List.append_assoc]
      exact ih t _
    obtain ⟨_,r⟩ := closes (-1) x g
    exact enlarge (r.begins trivial _) (by omega)

theorem bookSmall (xs : Records) : (book (xs.map down)).length≤(book xs).length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    have e : (down x).length≤x.length := shrinking x _
    simp only [book,closed,letters,List.flatMap_cons,List.map_cons,List.length_append,
      List.length_cons,List.length_nil,List.length_map] at *
    omega

theorem bookLimit (xs : Records) (x : Bits) (h : x∈xs) (p : rank x≠0)
    (d : Nat) (b : (rank x).natAbs<2^d) :
    Due (atPhase 0 (stream (book xs))) (d*(stream (book xs)).length) := by
  induction d generalizing xs x with
  | zero => rw [Nat.pow_zero] at b;omega
  | succ d ih =>
    rw [Nat.pow_succ] at b
    by_cases f : even xs
    · have u := f x h
      have z := ih _ _ (List.mem_map_of_mem (f:=down) h)
        (by rw [division];omega) (by rw [division];omega)
      have e := (complete xs f).later [] (by simpa only [List.nil_append] using z)
      simp only [List.append_nil] at e
      exact enlarge e (by
        rw [Nat.succ_mul]
        have p := Nat.mul_le_mul_left d (show (stream (book (xs.map down))).length≤
            (stream (book xs)).length by rw [lineSize,lineSize];have := bookSmall xs;omega)
        omega)
    have e := duringRound xs f []
    rw [List.append_nil] at e
    exact enlarge e (by rw [Nat.succ_mul];omega)

theorem withinBook (xs : Records) {m : Nat} (l : (book xs).length≤m) (a : Live 0 (book xs)) :
    Due (atPhase 0 (stream (book xs))) ((m.log2+1)*(7*m)) := by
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
  exact enlarge (bookLimit _ _ h t _ (Nat.lt_of_le_of_lt
    (by omega : (rank x).natAbs≤m) Nat.lt_log2_self))
    (Nat.mul_le_mul_left _ (by rw [lineSize];omega))

end Rule30.SparseTag
