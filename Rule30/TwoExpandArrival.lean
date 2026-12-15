import Rule30.TwoExpandMirror

/-! Exact return times, absence of stray arrivals and recognition
by the stationary cell of the finite-state reference line. -/
namespace Rule30.Two.Expand.Echo.Line
variable {Q : Type} {a : Q → Order Q} {s : State Q} {q : Q} {n t u : Nat}

theorem inbound (h : ¬done a s) (g : 0<s.2) (z : Pulse) (j : Nat)
    (l : j≤span (route a s) s.2) :
    iterateSource (update a) (arrival s z) (s.2+j)=
      incoming (tick a s).1 (route a s) s.2 j := by
  induction j with
  | zero =>
    rw [Nat.add_zero,outward h z s.2 g (Nat.le_refl _),incoming,show 4*s.2+s.2=5*s.2 by omega]
    have e : distance (route a s) 0=0 := by cases route a s <;> rfl
    simp [cargo,e]
  | succ j ih => rw [←Nat.add_assoc,last,ih (by omega),west _ _ _ _ _ (by omega)]

def duration (a : Q → Order Q) (s : State Q) := s.2+span (route a s) s.2

theorem restart (h : ¬done a s) (g : 0<s.2) (z : Pulse) :
    ∃ w, iterateSource (update a) (arrival s z) (duration a s)=arrival (tick a s) w := by
  have f : 5*s.2+span (route a s) s.2=4*(tick a s).2 := (Echo.run h).2
  rw [duration,inbound h g _ _ (Nat.le_refl _),incoming,f,full,Int.sub_self]
  exact ⟨_,rfl⟩

theorem silent (h : ¬done a s) (g : 0<s.2) (z : Pulse) (i : Nat) (l : i<duration a s) :
    ¬alarm a (iterateSource (update a) (arrival s z) i) := by
  by_cases b : i=0
  · subst i;rw [iterateSource,arrival,fires];exact fun e => h e.2
  by_cases w : i≤s.2
  · rw [outward h _ _ (by omega) w,fires];omega
  unfold duration at l
  rw [←Nat.add_sub_of_le (show s.2≤i by omega),inbound h g _ _ (by omega),incoming,fires]
  have := unfinished (route a s) s.2 (i-s.2) (by omega)
  omega

theorem exact_time (h : ¬done a s) : 4*s.2+duration a s=4*(tick a s).2 := by
  rw [←(Echo.run h).2]
  unfold back duration route
  omega

theorem transfer (a : Q → Order Q) (s : State Q) (g : 0<s.2) (z : Pulse) :
    Halts (tick a) (done a) s ↔ Halts (update a) (alarm a) (arrival s z) := by
  constructor
  · rintro ⟨k,h⟩
    induction k generalizing s z with
    | zero => exact ⟨0,(fires _ _ _ _ _).mpr ⟨rfl,h⟩⟩
    | succ k ih =>
      by_cases b : done a s
      · exact ⟨0,(fires _ _ _ _ _).mpr ⟨rfl,b⟩⟩
      obtain ⟨u,e⟩ := restart b g z
      obtain ⟨j,f⟩ := ih (tick a s) (Nat.lt_trans g (growing _ b g).2.2) u h
      exact ⟨duration a s+j,by rw [add,e];exact f⟩
  rintro ⟨k,h⟩
  induction k using Nat.strongRecOn generalizing s z with
  | ind k ih =>
    by_cases b : done a s
    · exact ⟨0,b⟩
    have l := Nat.le_of_not_gt (fun u => silent b g z k u h)
    obtain ⟨u,e⟩ := restart b g z
    rw [←Nat.add_sub_of_le l,add,e] at h
    have v : 0<duration a s := by unfold duration;omega
    obtain ⟨i,f⟩ := ih _ (show k-duration a s<k by omega) _ (Nat.lt_trans g (growing _ b g).2.2) u h
    exact ⟨i+1,f⟩

theorem correct (a : Q → Order Q) (s : State Q) (g : 0<s.2) :
    Halts (tick a) (done a) s ↔ Halts (update a) (alarm a) (initial s) := by
  obtain ⟨u,w⟩ := boot a s
  rw [transfer a s g .start]
  constructor
  · rintro ⟨k,h⟩
    exact ⟨4*s.2+k,by rw [add,u];exact h⟩
  rintro ⟨k,h⟩
  have l := Nat.le_of_not_gt (fun g => w _ g h)
  rw [←Nat.add_sub_of_le l,add,u] at h
  exact ⟨_,h⟩

theorem source (p : Q → Instr Q) (c : Config Q) :
    Halts (step p) (stopped p) c ↔
    Halts (update (table p)) (alarm (table p)) (initial (encode c 0)) :=
  (equivalent p c 0).trans (correct _ _ (positive _ _ _))

end Rule30.Two.Expand.Echo.Line
