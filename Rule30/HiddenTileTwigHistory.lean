import Rule30.HiddenTileTwigTrace

/-! The same complete western clock in every ordinary and edited
case. The packing checks concern the whole upper half at release. -/
namespace Rule30.HiddenTile.Twig
open Willow (Slot pair)
open Mast (Exact row trace West)
open Reed (history)

structure Result (w : Nat → Row) (i : Slot) : Prop where
  common : ∀t,t≤7376 → West (w t) (t%14)
  edge : w 7375 0=false
  release : ∃k,Exact (w 7376) 7376 (k-1) ∧ accepts i k=true

variable {x : Row} {i : Slot} {z t n u d j : Nat} {r : Bool}

private theorem partialRun (g : Exact x t z) (h : trace t z n≠0) (l : u≤n) :
    Exact (run x u) (t+u) (trace t z u-1) := by
  apply (g.traceRun (n:=u) _).2
  intro e
  rw [←Nat.add_sub_of_le l,Mast.trace_add,if_pos e] at h
  contradiction

private theorem edge (g : Exact x t z) (h : trace t z (n+1)≠0)
    (e : t+n=7375) : run x n 0=false := by
  have a := partialRun g h (Nat.le_succ n)
  rw [trace] at h
  split at h
  · rename_i p
    simp only [Bool.and_eq_true,bne_iff_ne,Mast.ok,beq_iff_eq] at p
    have f := p.2.1
    rw [e,show Mast.clock (7375%14)=false by decide,show Mast.shield (7375%14)=false by decide,
      Bool.false_or,Bool.false_or] at f
    exact (a.2 1 0 (by decide)).trans f
  contradiction

theorem present (i : Slot) : Result (run (row (seed i))) i := by
  have h := ordinary i
  rw [Mast.checked_eq] at h
  have a := h
  simp only [accepts,Bool.and_eq_true,bne_iff_ne] at a
  have b := Mast.installed (seed i)
  refine ⟨?_,edge b a.1.1 (by decide),_,?_,h⟩
  · intro t l
    simpa only [Nat.zero_add] using (partialRun b a.1.1 l).1
  exact (b.traceRun a.1.1).2

theorem changed (e : Strike d j) :
    Result (history (row (seed (pair true r))) d j) (pair false r) := by
  have l : d≤7375 := by rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  have h := edited r e
  simp only [swapped,Mast.checked_eq,Bool.and_eq_true,bne_iff_ne] at h
  have p := h.2
  simp only [accepts,Bool.and_eq_true,bne_iff_ne] at p
  have a := ((Mast.installed _).traceRun h.1).2
  rw [Nat.zero_add] at a
  have b := a.change j
  refine ⟨?_,?_,_,?_,h.2⟩
  · intro u f
    rw [history]
    split
    · exact (present _).common _ f
    have z := (partialRun b p.1.1 (u:=u-d) (by omega)).1
    rwa [Nat.add_sub_of_le (by omega : d≤u)] at z
  · rw [history,if_neg (by omega)]
    apply edge b
    · rw [show 7375-d+1=7376-d by omega];exact p.1.1
    omega
  rw [history,if_neg (by omega)]
  have z := (b.traceRun p.1.1).2
  rwa [Nat.add_sub_of_le (by omega : d≤7376)] at z

end Rule30.HiddenTile.Twig
