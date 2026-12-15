import Rule30.WatchHeadCanalSyncBoard

/-! Absolute detector 000111. The first positive input reaches it at
the corresponding visit on a grid of ordinary ticks. Misses at all
other ticks before arrival and permanent silence are both explicit. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Sync
open Compass.Pulse (Word)
open Latch (translate move)
open Edge (detector)

theorem quietField (u : Nat) : ¬detector.fires (run field u) := by
  rw [field,move,Edge.matchesAt]
  intro e
  apply (Edge.word ⟨1,by decide⟩ u).1
  intro i
  have f := e i
  rw [translate,show 0+↑i.val-(27:Int)= -(27:Int)+↑i.val by omega] at f
  exact f

theorem periodic (m j : Nat) (i : Fin 6) :
    run field (time m j) (0+↑i.val)=decide (i.val=0 ∨ 3≤i.val) := by
  rw [field,move,translate,show 0+↑i.val-(27:Int)= -(27:Int)+↑i.val by omega]
  refine (Edge.word ⟨1,by decide⟩ (time m j)).2 ?_ i
  change (time m j+27)%13=1
  unfold time
  omega

theorem pattern {y : Row} {m j : Nat} (p : ∀ i>0, y i=run field (time m j) i) :
    detector.fires y ↔ y 0=false := by
  rw [Edge.matchesAt]
  refine ⟨fun q => q ⟨0,by decide⟩,?_⟩
  intro g i
  by_cases e : i.val=0
  · simp [e,g]
  rw [p _ (by omega),periodic]
  simp [e]

variable {w : Word} {i : Nat}

theorem before (h : Grid.First w i) (u : Nat) (hu : u<time w.length i) :
    ¬detector.fires (run (board w) u) := by
  rw [Edge.matchesAt]
  intro e
  apply quietField u
  rw [Edge.matchesAt]
  intro j
  exact (((edge h).after u).2 _ (by unfold point;omega)).symm.trans (e j)

theorem reached (h : Grid.First w i) :
    Rightmost (run (board w) (time w.length i)) (run field (time w.length i)) 0 := by
  have v := (edge h).after (time w.length i)
  rw [show point w.length i+↑(time w.length i)=0 by unfold point;omega] at v
  exact v

theorem active (h : Grid.First w i) : detector.fires (run (board w) (time w.length i)) := by
  rw [pattern (reached h).2]
  have f := (reached h).1
  rw [show run field (time w.length i) 0=true from periodic _ _ ⟨0,by decide⟩] at f
  exact Bool.eq_false_iff.mpr f

theorem off (h : true∉w) (u : Nat) : ¬detector.fires (run (board w) u) := by
  rw [same h]
  exact quietField u

theorem answers (w : Word) : detector.eventually (board w) ↔ true∈w := by
  constructor
  · rintro ⟨u,e⟩
    exact Classical.byContradiction fun h => off h u e
  intro h
  obtain ⟨i,g⟩ := (Grid.occurs w).mp h
  exact ⟨_,active g⟩


variable {j : Nat}

theorem openTail (h : Grid.ready w j) (k : Int) (p : 0<k) :
    run (board w) (time w.length j) k=run field (time w.length j) k := by
  by_cases e : true∈w
  · obtain ⟨i,g⟩ := (Grid.occurs w).mp e
    have v := h i g
    exact ((edge g).after _).2 k (by have := order w.length v;unfold point;omega)
  rw [same e]

theorem earlier (h : Grid.ready w j) (u : Nat) (l : u<time w.length j) :
    ¬detector.fires (run (board w) u) := by
  by_cases e : true∈w
  · obtain ⟨i,g⟩ := (Grid.occurs w).mp e
    have v := h i g
    exact before g _ (by have := order w.length v;omega)
  exact off e u

theorem sample (h : Grid.ready w j) :
    run (board w) (time w.length j) 0=(!(w[j]?).getD false) := by
  by_cases e : true∈w
  · obtain ⟨i,g⟩ := (Grid.occurs w).mp e
    rcases Nat.eq_or_lt_of_le (h i g) with rfl|v
    · rw [g.hit.1]
      exact (pattern (reached g).2).mp (active g)
    rw [g.earlier v,((edge g).after (time w.length j)).2 _ (by have := later w.length v;unfold point;omega)]
    exact periodic _ _ ⟨0,by decide⟩
  have f : (w[j]?).getD false=false := by
    cases g : w[j]? with
    | none => rfl
    | some b =>
      cases b
      · rfl
      exact False.elim (e (List.mem_of_getElem? g))
  rw [same e,f]
  exact periodic _ _ ⟨0,by decide⟩

theorem request (h : Grid.ready w j) :
    detector.fires (run (board w) (time w.length j)) ↔ w[j]?=some true := by
  rw [pattern (openTail h),sample h]
  cases w[j]? <;> simp

theorem edit (h : Grid.ready w j) (v : Bool) :
    detector.fires (trial (run (board w) (time w.length j)) 0 v) ↔ v=false := by
  rw [pattern (m:=w.length) (j:=j) (by
    intro k hk
    rw [trial,if_neg (by omega),openTail h k hk]),trial,if_pos rfl]

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Sync
