import Rule30.ForwardLoomMerge
import Rule30.CompassQueueFlareEdit

/-!
An exact physical cutoff for every upper word. The station has no
clock input. Ties are rejected by one cell of the arriving word, then
the shield locks out every future word.
-/
namespace Rule30.ForwardLoom.Valve
open Rotor.Front.Pair.Compass.Queue.Flare
open Center.Reverse (word crop)
open Center (word_bit)

variable {x : Row} {n d t : Nat}

theorem switch (h : Clear x 0) :
    join x 0=Copy.flip x 11 ∧ Socket (join x 0) 0 ∧ join x 0 (terminal 0)=true := by
  refine ⟨?_,?_,?_⟩
  · funext i
    by_cases e : i=11
    · subst i
      rw [Copy.flip,if_pos rfl,h.western _ (by decide),h _ (by decide)]
      decide
    rw [Copy.flip,if_neg e,join]
    split
    · rw [h _ (by dsimp [ray] at *;omega)]
      simp only [west,if_neg e]
    rfl
  · constructor
    · intro i hi
      change i<6 at hi
      rw [h.western _ (by omega)]
      simp only [west,if_neg (by omega : i≠11)]
      rw [plain]
      apply same
      change (12-39*↑(0:Nat)+i)%143=(18+(i-6))%143
      omega
    change word (join x 0) 6 7=48
    simp only [word]
    repeat rw [h.western _ (by omega)]
    decide
  rw [h.western _ (by decide)]
  decide

theorem protectedProbe (h : Clear x 0) : ¬probe.eventually (join x 0) := by
  rintro ⟨s,e⟩
  have q := ((switch h).2.1.protected (switch h).2.2 s).2
  change (shield (s%11)).testBit (word (run (join x 0) s) 6 9)=true at q
  rw [(list _).mp e] at q
  have absent : ∀ i : Fin 11, (shield i.val).testBit 400=false := by decide +kernel
  rw [absent ⟨s%11,by omega⟩] at q
  contradiction

private theorem near (h : Clear x d) (a : d<6) : ¬probe.fires (join x d) := by
  intro g
  have e : word (join x d) 6 9%256=word (join x d) 6 8 := crop _ _ _
  rw [(list _).mp g] at e
  have changes : ∀ k : Fin 6, 400%256≠word (west k.val) 6 8 := by decide +kernel
  apply changes ⟨d,a⟩
  dsimp only
  rw [e]
  simp only [word]
  repeat rw [h.western _ (by omega)]

theorem noEarly (h : Armed (east x) (site n)) (a : aligned (n+1) d)
    (b : t<d) (wait : ∀ j≤t, ¬lit (run (east x) j)) :
    ¬probe.fires (run (join x d) t) := by
  by_cases far : t+6≤d
  · intro f
    apply wait t (by omega)
    rw [runEast]
    apply implies
    intro i
    rw [←above x d t (probe.start+↑i.val) (by
      change _<(6:Int)+_;dsimp [ray];omega)]
    exact f i
  have z (s : Nat) (hs : s≤t) := field h a (show s≤d by omega)
    (fun j hj => wait j (by omega))
  rw [countdown (by omega) (fun s hs => z s (by omega))]
  exact near (z _ (by omega)) (by omega)

theorem exclude (h : Armed (east x) (site n)) (a : aligned (n+1) d)
    (wait : ∀ j<d, ¬lit (run (east x) j)) : ¬probe.eventually (join x d) := by
  rintro ⟨s,e⟩
  by_cases b : s<d
  · exact noEarly h a b (fun j hj => wait j (by omega)) e
  rw [show s=d+(s-d) by omega,run_add,countdown (Nat.le_refl d)
    (fun t ht => field h a (by omega) (fun j hj => wait j (by omega))),Nat.sub_self] at e
  have z := field h a (Nat.le_refl d) wait
  rw [Nat.sub_self] at z
  exact protectedProbe z ⟨_,e⟩

/-- On a tie the nine-cell candidate arrives intact in the reference
run. In the merged orbit exactly site 11 differs on that tick. -/
theorem tie (h : Armed (east x) (site n)) (a : aligned (n+1) d)
    (f : first (east x) d) :
    probe.fires (run x d) ∧ run (join x d) d=Copy.flip (run x d) 11 ∧
    ¬probe.eventually (join x d) := by
  refine ⟨arrival h f,?_,exclude h a f.2⟩
  rw [countdown (Nat.le_refl d)
    (fun t ht => field h a (by omega) (fun j hj => f.2 j (by omega))),Nat.sub_self]
  have z := field h a (Nat.le_refl d) f.2
  rw [Nat.sub_self] at z
  exact (switch z).1

theorem exact_time (h : Armed (east x) (site n)) (a : aligned (n+1) d) (t : Nat) :
    At (join x d) t ↔ first (east x) t ∧ t<d := by
  constructor
  · intro g
    by_cases b : t<d
    · have none (s : Nat) (hs : s<t) : ¬lit (run (east x) s) := by
        have aux (i : Nat) : i<t → ¬lit (run (east x) i) := by
          induction i using Nat.strongRecOn with
          | ind i ih =>
            intro hi f
            exact g.2 i hi (precedence h a
              ⟨f,fun j hj => ih j hj (by omega)⟩ (by omega)).1
        exact aux s hs
      refine ⟨⟨?_,none⟩,b⟩
      apply Classical.byContradiction
      intro f
      apply noEarly h a b _ g.1
      intro j hj
      rcases Nat.lt_or_eq_of_le hj with c|c
      · exact none j c
      rwa [c]
    apply False.elim
    apply exclude h a _ ⟨t,g.1⟩
    intro j
    induction j using Nat.strongRecOn with
    | ind j ih =>
      intro hj f
      exact g.2 j (by omega) (precedence h a
        ⟨f,fun i hi => ih i hi (by omega)⟩ hj).1
  exact fun f => precedence h a f.1 f.2

theorem threshold (h : Armed x (site (n+1))) (a : aligned (n+1) d) (t : Nat) :
    At (join x d) t ↔ ∃ k, firstLow x (site (n+1)) k ∧ t=11*k+11+flightTime n ∧ t<d := by
  rw [exact_time (raise h) a,(raise h).time]
  simp only [firstLow,pair]
  constructor
  · rintro ⟨⟨k,f,u⟩,v⟩
    exact ⟨k,f,u,v⟩
  rintro ⟨k,f,u,v⟩
  exact ⟨⟨k,f,u⟩,v⟩

theorem heard (h : Armed x (site (n+1))) (a : aligned (n+1) d) :
    probe.eventually (join x d) ↔
      ∃ k, low x (site (n+1)) k ∧ 11*k+11+flightTime n<d := by
  constructor
  · rintro ⟨t,f⟩
    have e : ∃ u, At (join x d) u := by
      induction t using Nat.strongRecOn with
      | ind t ih =>
        by_cases early : ∃ i<t,probe.fires (run (join x d) i)
        · obtain ⟨i,b,z⟩ := early
          exact ih i b z
        exact ⟨t,f,fun i b z => early ⟨i,b,z⟩⟩
    obtain ⟨u,r⟩ := e
    obtain ⟨k,z,eq,b⟩ := (threshold h a u).mp r
    exact ⟨k,z.1,by omega⟩
  rintro ⟨k,f,b⟩
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases early : ∃ i<k,low x (site (n+1)) i
    · obtain ⟨i,l,z⟩ := early
      exact ih i l z (by omega)
    exact ⟨_,((threshold h a _).mpr
      ⟨k,⟨f,fun i l z => early ⟨i,l,z⟩⟩,rfl,b⟩).1⟩

end Rule30.ForwardLoom.Valve
