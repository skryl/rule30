import Rule30.DoubleLiveEncoding

/-!
A third input for the live unary comparator. At tick 59 the pattern
11,00,1* on three successive pairs gives one fixed literal word at
sites −126 through 2. No restrictions on earlier or later pairs, the
unused bead or the positive half of the row are needed.
-/
namespace Rule30.Double.Live.Route

private def bit (i : Nat) :=
  decide (i=125 ∨ (i≠0 ∧ i≤124 ∧ i%2=0))

def alarm : Detector :=
  ⟨-126,List.ofFn (fun i : Fin 129 => bit i.val),by
    intro e
    have a := congrArg List.length e
    rw [List.length_ofFn,List.length_nil] at a
    contradiction⟩

private theorem pattern_iff (x : Row) :
    alarm.fires x ↔ ∀ i : Nat, i<129 → x (-126+i)=bit i := by
  constructor
  · intro h i l
    have e := h ⟨i,by simpa only [alarm,List.length_ofFn] using l⟩
    simpa only [alarm,List.get_eq_getElem,List.length_ofFn,List.getElem_ofFn] using e
  intro h i
  have e := h i.val (by simpa only [alarm,List.length_ofFn] using i.isLt)
  simpa only [alarm,List.get_eq_getElem,List.length_ofFn,List.getElem_ofFn] using e

theorem necessary {x : Row} (h : alarm.fires x) : probe false x ∧ x (-126)=false := by
  rw [pattern_iff] at h
  exact ⟨⟨h 126 (by decide),h 128 (by decide),h 64 (by decide),h 62 (by decide)⟩,h 0 (by decide)⟩

variable {x : Row} {b c : Train}

private theorem blanks (n : Nat) (u : b (n+1)=false) (v : c (n+1)=false)
    (k : Nat) (l : 0<k) (s : k<126) : level b c (64*n+59+k)=true := by
  by_cases a : k=62
  · rw [show 64*n+59+k=64*(n+1)+57 by omega,level_b,u];rfl
  by_cases d : k=64
  · rw [show 64*n+59+k=64*(n+1)+59 by omega,level_c,v];rfl
  exact level_high _ _ (by omega) (by omega)

/-- The control bit occupies a single site whenever the comparison succeeds. -/
theorem control (h : Fits x b c) (n : Nat) (u : b (n+1)=false) (v : c (n+1)=false) :
    run x (64*n+59) (-126)=(!b (n+2)) := by
  have e := h.west_at (64*n+59) 126
  rw [west_gap _ _ _ (by decide) (blanks n u v),
    show 64*n+59+126=64*(n+2)+57 by omega,level_b] at e
  exact e.trans (Bool.xor_false _)

private theorem body (h : Fits x b c) (n : Nat)
    (p : b n=true) (q : c n=true) (u : b (n+1)=false) (v : c (n+1)=false)
    (j : Nat) (z : j≠0) (hj : j<129) : run x (64*n+59) (-126+j)=bit j := by
  by_cases l : j<125
  · let i := 126-j
    rw [show (-126:Int)+↑j= -↑i by unfold i;omega,h.west_at,
      west_gap _ _ _ (by unfold i;omega)
        (fun k a w => blanks n u v k a (by unfold i at w;omega)),
      blanks n u v i (by unfold i;omega) (by unfold i;omega),bit]
    by_cases e : j%2=0
    · rw [decide_eq_false (show ¬i%2=1 by unfold i;omega),decide_eq_true (by omega)];rfl
    rw [decide_eq_true (show i%2=1 by unfold i;omega),decide_eq_false (by omega)];rfl
  obtain ⟨_,_,a,d,e⟩ := h.heads n
  rw [q] at a
  rw [p] at e
  rcases show j=125 ∨ j=126 ∨ j=127 ∨ j=128 by omega with rfl|rfl|rfl|rfl
  · have w := h.west_at (64*n+59) 1
    rw [west,level_c,q,level_high _ _ (by omega) (by omega)] at w
    exact w
  · exact a
  · exact d
  exact e

/-- Successful shape of a comparison, including when its final program
bit disables the alarm. The other 128 literal bits are the same. -/
def comparison (x : Row) := alarm.fires (fun j => if j= -126 then false else x j)

theorem coincidence (h : Fits x b c) (n : Nat)
    (p : b n=true) (q : c n=true) (u : b (n+1)=false) (v : c (n+1)=false) :
    comparison (run x (64*n+59)) ∧ run x (64*n+59) (-126)=(!b (n+2)) := by
  refine ⟨?_,control h n u v⟩
  rw [comparison,pattern_iff]
  intro j l
  by_cases z : j=0
  · subst j;rfl
  rw [if_neg (by omega)]
  exact body h n p q u v j z l

def matchAt (b c : Train) (n : Nat) :=
  b n=true ∧ c n=true ∧ b (n+1)=false ∧ c (n+1)=false ∧ b (n+2)=true

/-- The complete firing set, including times between the input pulses. -/
theorem event (h : Fits x b c) (t : Nat) :
    alarm.fires (run x t) ↔ ∃ n, t=64*n+59 ∧ matchAt b c n := by
  constructor
  · intro e
    obtain ⟨r,w⟩ := necessary e
    obtain ⟨n,rfl,p,q,u,v⟩ := (h.probe_iff false t).mp r
    rw [control h n u v] at w
    exact ⟨n,rfl,p,q,u,v,by simpa using w⟩
  rintro ⟨n,rfl,p,q,u,v,a⟩
  rw [pattern_iff]
  intro j hj
  by_cases z : j=0
  · subst j
    exact (control h n u v).trans (congrArg Bool.not a)
  exact body h n p q u v j z hj

end Rule30.Double.Live.Route
